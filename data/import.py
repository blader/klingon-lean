"""Build the offline lexicon from the Apache-2.0 boQwI' distribution."""
import hashlib
import io
import re
from pathlib import Path
import sys
import tarfile
from urllib.request import urlopen
from xml.etree import ElementTree

revision = "62007fec5d29cb13d9189cb2a406287c131bcf56"
url = f"https://codeload.github.com/De7vID/klingon-assistant-data/tar.gz/{revision}"
digest = "3bf9015c5a870713de8625872365399564f328576d4ecd25c71e1dcd16f3eb85"
target = Path(__file__).parent
blob = Path(sys.argv[1]).read_bytes() if len(sys.argv) > 1 else urlopen(url, timeout=90).read()
if hashlib.sha256(blob).hexdigest() != digest:
    raise ValueError("Unexpected archive. Review upstream revisions before importing.")

pattern=r"\b(?:unclear|unconfirmed|unknown|not (?:yet )?(?:known|clear|certain|specified|confirmed|sure)|unsure|uncertain|ambiguous|conflicting|contradict\w*|debat\w+|disputed|speculat\w+|undetermined|unresolved|questionable|inconsistent|we (?:don't|do not) know|not enough (?:information|evidence)|whether)\b"
flags = []
rows = []
examples = set()
with tarfile.open(fileobj=io.BytesIO(blob)) as archive:
    members = {m.name.split("/", 1)[1]: m for m in archive if m.isfile()}
    (target / "LICENSE").write_bytes(archive.extractfile(members["LICENSE"]).read())
    for name in sorted(members):
        if not name.startswith("mem-") or not name.endswith(".xml"):
            continue
        n = int(name[4:6])
        if not 1 <= n <= 28:
            continue
        block = archive.extractfile(members[name]).read()
        for row in ElementTree.fromstring(b"<root>" + block + b"</root>"):
            fields = {c.get("name"): " ".join((c.text or "").split()) for c in row}
            # Extract just Klingon text from sentence references, never translations.
            examples.update(re.findall(r"\{([^{}:]+):sen(?=[:@}])", fields.get("examples", "")))
            word = fields["entry_name"]
            for field in ("notes", "hidden_notes", "definition"):
                note = re.sub(r"\{([^}:]+)[^}]*\}", r"\1", fields.get(field, ""))
                for match in re.finditer(pattern, note, re.I):
                    flags.append("\t".join([str(len(flags)+1), name, str(len(rows)+1),
                                              word, field, str(match.start()), match.group()]))
            pos = fields["part_of_speech"]
            section = {26:"affix", 27:"extra", 28:"example"}.get(n, "main")
            rows.append("\t".join([word, pos, section, fields["definition"]]))
assert len(rows) == 6531
(target / "lexicon.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")

sentences = {row.split("\t")[0] for row in rows if row.split("\t")[1].startswith("sen")}
supplement = sorted(examples - sentences)
(target / "examples.txt").write_text("\n".join(supplement) + "\n", encoding="utf-8")

header = "ID\tXML\tTSV row\tHeadword\tField\tOffset in normalized field\tMatch"
assert len(flags) == 183
(target / "review.tsv").write_text("\n".join([header, *flags]) + "\n", encoding="utf-8")

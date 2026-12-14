"""Build the project modules in a fresh directory. No Lake or Mathlib."""
from pathlib import Path
import os, subprocess, tempfile, re

def check():
    root = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(dir=root) as t:
        env = {k:v for k,v in os.environ.items() if not k.startswith("LEAN")}
        env.update(LEAN_PATH=t, TMP=t, TEMP=t, TMPDIR=t)
        def run(*args):
            proc = subprocess.run(["lean", *args], cwd=root, env=env,
                                  capture_output=True, timeout=180)
            msg = (proc.stdout+proc.stderr).decode("utf8")
            print(msg,end="",flush=True)
            proc.check_returncode()
            return msg
        if "version 4.36.0," not in run("--version"):
            raise RuntimeError("use Lean 4.36.0")
        for m in ["ReflectedLine","DeletionInduction","FourColumns"]:
            src = (root/(m+".lean")).read_text(encoding="utf-8-sig")
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b",src):
                raise ValueError(m)
            out = run("-j1","-o",str(Path(t)/(m+".olean")),m+".lean")
        for th in ["four_columns_iff","original"]:
            result = re.search(r"TightBudget\."+th+r"' depends on axioms:\s*\[([^\]]*)\]",out)
            if not result or set(result[1].split(", ")) != {"propext","Classical.choice","Quot.sound"}:
                raise RuntimeError(th)
if __name__=="__main__":
    check()

"""Make a pairing file or check it using only the input definition."""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import verify

def read(name):
    return json.loads(Path(name).read_text(encoding='utf-8-sig'))

if __name__=='__main__':
    action,casefile,output=sys.argv[1:]
    cols=read(casefile)
    if action=='make':
        from pairing import solve
        rows=solve(cols)
        if rows is None:
            raise ValueError("no witness")
        if not verify(cols,rows):
            raise ArithmeticError("invalid result")
        with open(output,'x',encoding='utf8') as out:
            json.dump(rows,out)
    elif action=='check':
        rows=read(output)
    else:
        raise ValueError('expected make or check')
    if not verify(cols,rows):
        raise ValueError('invalid witness')
    print('verified pairs',sum(map(len,rows)))

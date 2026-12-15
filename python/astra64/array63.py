"""Small standard-library reader for the three pinned, public-schema arrays."""
import hashlib, os, struct, ast
from pathlib import Path
from zipfile import ZipFile
from math import prod
from certify import X, need

def read(f,name,shape,dtype):
    raw=f.read(name+'.npy')
    need(raw[:8]==b'\x93NUMPY\x01\x00','npy version')
    start=10+int.from_bytes(raw[8:10],'little')
    meta=ast.literal_eval(raw[10:start].decode('ascii').strip())
    need(meta==dict(descr=dtype,fortran_order=False,shape=shape),'unexpected array layout')
    return struct.unpack('<'+str(prod(shape))+{'<f8':'d','<i8':'q'}[dtype],raw[start:])

def load():
    src=Path(os.environ.get("A100_RESULTS","../track-b-a100-audit"))/"main.npz"
    need(hashlib.sha256(src.read_bytes()).hexdigest()==Path('Inputs.sha256').read_text().split()[0],"input")
    with ZipFile(src) as f:
        need(read(f,'states',(243,5),'<i8')==sum(X,()),'state order')
        laws=read(f,'laws',(19,4,2,2,243),'<f8')
        gap=read(f,'gap',(243,),'<f8')
    return gap,[(laws[j:j+243],laws[j+243:j+486]) for j in range(0,len(laws),486)]

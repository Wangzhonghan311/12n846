"""Adversarial arithmetic controls for the certificate. No files modified."""
from pathlib import Path
path = Path(__file__).resolve().parents[1] / 'verify.py'
text = path.read_text(encoding='utf-8')

def changed(old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    env = {'__name__':'variant'}
    exec(compile(text.replace(old,new),str(path),'exec'),env)
    return env

for old,new,error in [('(1,7,2,6)','(1,6,2,7)','census identity'),
                      ('(97,1339)','(97,1338)','nontrivial unit-circle point'),
                      ('U = (700,','U = (699,','relations'),
                      ('if wrap:\n                        put(i+110','if False:\n                        put(i+110',
                       'simple root failed')]:
    try:
        changed(old,new)['main']()
    except ArithmeticError as ex:
        if error not in str(ex): raise
        print('PASS: rejected',old.splitlines()[0],str(ex))
    else:
        raise ArithmeticError('accepted a faulty variant')

# With +3/d and d=1 the second factor has the SAME simple zero.
# Change both the tested sign and the sign guard in memory so that the
# matrix computation must expose the problem, without relying on the guard.
wrong = text.replace('partner=(-3*','partner=(3*').replace('d*partner+3','d*partner-3')
env={'__name__':'wrong_sign'}
exec(compile(wrong,str(path),'exec'),env)
try:
    env['main']()
except ArithmeticError as ex:
    if ex.args!=(('unexpected zero',1,3,env['t1']),): raise
    print('PASS: the wrong pairing sign collides already at d=1')
else:
    raise ArithmeticError('accepted a faulty sign')

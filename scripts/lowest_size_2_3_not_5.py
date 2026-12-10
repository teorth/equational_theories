"""Find a law with models of sizes 2, 3 but not 5

This script goes through all low-lying laws, calling mace4 to find models
of size 2, 3, 5, and stopping when a law is found that has the first two
sizes and not the third.  Size 4 cannot be the first absent size as the
product of two size-2 magmas has size 4.  As an optimization, if among
the size-2 magmas one has the constant magma [[0, 0], [0, 0]] or either
of the two projection magmas [[0, 0], [1, 1]] or [[0, 1], [0, 1]], then
the equation easily has full spectrum (just extend the constant
operation or the projection operation to any carrier set), so there is
no search for models of sizes 3 and 5.
"""

from itertools import product
from find_equation_id import all_eqs, Equation, shape_order
import subprocess
import re


### mace4
PIPE = subprocess.PIPE
MACE4 = "./mace4"
MAX_SECONDS = 1
def run_one(*popenargs, input=None, timeout=None, check=False, **kwargs):
    with subprocess.Popen(*popenargs, text=True, stdin=PIPE, stdout=PIPE, stderr=PIPE, **kwargs) as process:
        try:
            stdout, stderr = process.communicate(input, timeout=timeout)
        except subprocess.TimeoutExpired as exc:
            process.kill()
            process.wait()
            raise
        except:
            process.kill()
            raise
        retcode = process.poll()
        if check and retcode:
            raise subprocess.CalledProcessError(retcode, process.args,
                                                output=stdout, stderr=stderr)
    return subprocess.CompletedProcess(process.args, retcode, stdout, stderr)

def models(eq1, *, max_models=1, max_seconds=0, check_timeout=False, extra0='', extra1='', extra2='', timeout=None):
    if max_seconds == 0:
        max_seconds = MAX_SECONDS
    eq1_list = to_list(eq1)
    equation1 = [eq_str(eq) for eq in eq1_list]
    task = _models_task(equation1, extra0, extra1, extra2, max_models, max_seconds)
    try:
        maceproc = run_one(MACE4, input=task, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        return False
    if check_timeout and (maceproc.returncode in [1, 4, 5, 7]):
        print(f"timeout for Equation {eq.id}: {eq}")
    interpretations = '\n'.join(re.findall('(?s)interpretation.*?\\]\\)\\.', maceproc.stdout))
    return [[[int(s) for s in row.split(",")]
             for row in re.split(",\n\\s*", model)]
            for model in re.findall("\\d+(?:,\\s?\\d+)+(?:,\n\\s*\\d+(?:,\\s?\\d+)+)+", interpretations)]

def _models_task(equation1, extra0, extra1, extra2, max_models, max_seconds):
    return f'''
assign(selection_order, 2).
assign(selection_measure, 1).
assign(max_models, {max_models}).
assign(max_seconds, {max_seconds}).
assign(iterate_up_to, 100).
{extra0}
formulas(sos).
{extra1}
{'.'.join(equation1) + '.' if equation1 else ''}
end_of_list.
formulas(goals).
{extra2}
end_of_list.'''


### Helpers about equations
def to_list(eq):
    if isinstance(eq, Equation):
        return [eq]
    try:
        result = list(iter(eq))
    except TypeError:
        result = [eq]
    return result

def to_eq(eq):
    if isinstance(eq, Equation):
        return eq
    if isinstance(eq, str):
        return Equation.from_str(eq)
    try:
        eq_int = int(eq)
    except:
        eq_int = 0
    if eq_int > 0:
        return Equation.from_id(eq_int)
    elif eq_int == 0:
        raise ValueError("eq cannot be 0")
    return eq

def eq_str(eq):
    return str(to_eq(eq)).replace("◇", "*")


### The check itself
for order in range(7):
    for eq in all_eqs(order):
        print(eq.id, end='\r')
        m2 = models(eq, max_models=-1, extra0="assign(domain_size, 2).")
        if ([[0,0],[0,0]] in m2 or [[0,0],[1,1]] in m2 or [[0,1],[0,1]] in m2):
            continue # easily full spectrum
        if (m2
            and models(eq, extra0="assign(domain_size, 3).")
            and not models(eq, extra0="assign(domain_size, 5).")):
            print(eq.id, eq)
            quit()

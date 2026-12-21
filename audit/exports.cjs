// Optional after regenerating the three named exports. Node.js, no dependencies.
// Read one file at a time. Decode only name records and declaration headers.
'use strict'
const fs = require('node:fs')
const crypto = require('node:crypto')
const assert = require('node:assert/strict')
const { StringDecoder } = require('node:string_decoder')
const config = JSON.parse(fs.readFileSync('comparator.json', 'utf8'))
const read = f => fs.readFileSync(f,'utf8').replaceAll('\r\n','\n')
const library = [...read('audit/proofs.log').matchAll(/^'([^']+)'/gm)]
  .map(m=>m[1]).filter(n=>!n.startsWith('ATG.'))
async function inspect(mod, wanted) {
  const stream = fs.createReadStream('.work/'+mod+'.ndjson',{highWaterMark:256*1024})
  const hash = crypto.createHash('sha256')
  const names = new Map([[0,'']]), got = new Map(), axioms = []
  const decoder = new StringDecoder('utf8')
  let tail = ''
  function record(line) {
    if(!/^\{"(in|def|thm|opaque|axiom|inductive)"/.test(line)) return
    const data=JSON.parse(line)
    if('in' in data){
      const p=data.str || data.num, segment=data.str ? p.str : String(p.i)
      if(p.pre === 0 || names.has(p.pre)){
        const n = p.pre===0 ? segment : names.get(p.pre)+'.'+segment
        if(p.pre!==0 || ['_private','ArithmeticTensorCore','ATG',...config.permitted_axioms.map(x=>x.split('.')[0])].includes(n)) names.set(data.in,n)
      }
      return
    }
    const kind=Object.keys(data)[0]
    const ds=data.inductive ? data.inductive.types : [data[kind]]
    for(const decl of ds) {
      const name=names.get(decl.name)
      if(kind==='axiom') {
        assert(config.permitted_axioms.includes(name),'unexpected axiom index '+decl.name)
        axioms.push(name)
      }
      if(name) got.set(name,kind)
    }
  }
  for await (const chunk of stream) {
    hash.update(chunk)
    const lines=(tail+decoder.write(chunk)).split('\n')
    tail=lines.pop()
    for(const line of lines) record(line)
  }
  record(tail+decoder.end())
  const digest=hash.digest('hex').toUpperCase()
  assert(read('audit/export-'+mod.toLowerCase()+'.log').includes('Export SHA256: '+digest))
  assert(wanted.length>0)
  for(const name of wanted){
    assert(got.has(name),'missing declaration '+name)
    if(mod!=='Library') assert.equal(got.get(name),'thm')
  }
  console.log('PASS',mod,digest)
  console.log('Matched',wanted.length,'explicit declaration headers, including',wanted.filter(n=>n.startsWith('_private.')).length,'private headers')
  console.log('Axiom declarations in export:',axioms.sort().join(', '))
}
async function main(){
  for(const name of ['Solution','Challenge','Library'])
    await inspect(name,name==='Library'?library:config.theorem_names)
}
main().catch(err=>{console.error(err);process.exitCode=1})

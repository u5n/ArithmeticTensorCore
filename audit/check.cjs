// Verify the committed evidence using Node.js from the package root.
// This checks consistency. Regenerate the evidence with the commands in VERIFICATION.md.
const fs=require('fs'), assert=require('assert/strict')
const contents=f=>fs.readFileSync(f,'utf8').replaceAll('\r\n','\n')
const lib=fs.readdirSync("ArithmeticTensorCore").filter(f=>f.endsWith(".lean")).map(f=>'ArithmeticTensorCore/'+f)
const allowed=new Set(JSON.parse(contents('comparator.json')).permitted_axioms)
let count=0
for (const [files,driver,log] of [[lib.concat('Solution.lean'),'AxiomAudit.lean','proofs'],[['Challenge.lean'],'ChallengeAudit.lean','statements'],[['ImportCheck.lean'],'ImportCheck.lean','import'],[['TargetTests.lean'],'TargetTests.lean','targets-solution']]){
 let decl=files.flatMap(f=>[...contents(f).matchAll(/^(?:(?:private|public|noncomputable|protected) )*(?:theorem|lemma|def|abbrev|structure|class|instance|opaque) ([\w.']+)/gm)].map(m=>m[1]))
 let audit=[...contents(driver).matchAll(/^#print axioms ([\w.']+)$/gm)].map(m=>m[1])
 let out=contents('audit/'+log+'.log')
 assert(out.includes('Exit code: 0'))
 assert(!/warning:|error:/i.test(out))
 let entries=[...out.matchAll(/^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/gm)]
 const covers=(n,l)=>l===n||l.endsWith('.'+n)
 const match=(source,targets)=>{let left=[...targets];for(const n of source){const i=left.findIndex(k=>covers(n,k));assert(i>=0,'Missing '+n);left.splice(i,1)}assert.deepEqual(left,[])}
 match(decl,audit)
 match(audit,entries.map(m=>m[1]))
 for(let [,n,names] of entries)if(names)for(let ax of names.split(/,\s+/))assert(allowed.has(ax),n+' uses '+ax)
 count+=entries.length
 console.log('PASS',driver,entries.length,'explicit declarations, directives and results matched')
}
let table=contents('ANCHORS.md'), lines=contents('Challenge.lean').split('\n')
let anchors=[...table.matchAll(/\[([\w.']+)\]\(Challenge.lean#L(\d+)\)/g)]
for (let [,name,no] of anchors)assert(lines[no-1].includes('theorem '+name.split('.').at(-1)+' '),name+' anchor mismatch')
assert.equal(anchors.length,[...contents('Challenge.lean').matchAll(/^(?:private )?theorem /gm)].length)
console.log('PASS',anchors.length,'Challenge declaration line references')
console.log('PASS',count,'explicit declarations checked in total, allowed axioms only')
for(const f of ['build','comparator','checker-export','con-ron','export-challenge','export-solution']){
 const log=contents('audit/'+f+'.log')
 assert(log.includes('Exit code: 0'),f)
 if(f==='build')assert(!/warning:|error:/i.test(log))
 if(['comparator','checker-export','con-ron'].includes(f)){
 for(const mod of ['challenge','solution']){
  let sha=contents('audit/export-'+mod+'.log').match(/Export SHA256: ([0-9A-F]{64})/)[1]
  assert(log.includes(sha))
 }}
}
const crypto=require('crypto')
const sha=f=>crypto.createHash('sha256').update(fs.readFileSync(f)).digest('hex').toUpperCase()
const ext=contents('audit/external.log')
assert(ext.includes('Exit code: 0')&&ext.includes(sha('ImportCheck.lean'))&&!/warning:|error:/i.test(ext))
const results=t=>t.split('Command: lake --wfail lean ImportCheck.lean\n')[1].split('Exit code:')[0]
assert.equal(results(ext), results(contents('audit/import.log')))
console.log('PASS separate Lake project, consumer file hash and output match')
console.log('PASS strict build, matching proof export hashes in all three successful replay logs')
const targets=contents('audit/targets-solution.log'), alt=contents('audit/targets-challenge.log')
assert(targets.includes(sha('TargetTests.lean')) && alt.includes(sha('TargetTests.lean')))
const other=fs.readFileSync('TargetTests.lean','utf8').replace('\nimport Solution','\nimport Challenge')
assert(alt.includes(crypto.createHash('sha256').update(other).digest('hex').toUpperCase()))
assert(alt.includes('Exit code: 0')&&!/warning:|error:/i.test(alt))
const targetResult=str=>str.split('\n').slice(str.split('\n').findIndex(l=>l.startsWith('Command: '))+1).join('\n').split('Exit code:')[0]
assert.equal(targetResult(targets),targetResult(alt))
console.log('PASS direct tests of the new ATG declarations in both modules')
const publics = [...contents('audit/proofs.log').matchAll(/^'(ArithmeticTensorCore\.[^']+)'/gm)].map(m=>m[1])
assert.equal(new Set(publics).size,127)
const auditLib=contents('audit/export-library.log')
assert(auditLib.includes('Exit code: 0'))
assert.deepEqual(auditLib.split('\n').find(l=>l.startsWith('Command: ')).split(' ').filter(x=>x.startsWith('ArithmeticTensorCore.')),publics)
const libSha=auditLib.match(/Export SHA256: ([0-9A-F]{64})/)[1]
for(const file of ['nanoda-library','con-ron-library','checker-library']){
 const evidence=contents('audit/'+file+'.log')
 assert(evidence.includes(libSha) && evidence.includes('Exit code: 0'),file)
}
console.log('PASS proof closure requested for all',publics.length,'explicit public library declarations, identical digest in NanoDa, con-ron and Lean receipts')
const extra=['HodgeComparison','FrobeniusTate','SymmetricTrace']
let checked=0
const codes=['ImportCheck.lean','TargetTests.lean'].map(contents).join('\n')
for(const m of extra){
 const file='ArithmeticTensorCore/'+m+'.lean'
 const names=[...contents(file).matchAll(/^theorem ([\w.']+)/gm)].map(t=>t[1])
 for(const name of names){
  const row=table.split('\n').find(l=>l.includes('['+name+']('+file+'#L'))
  assert(row&&row.includes('ImportCheck.lean#L')&&/P\d+ .*p{1,2}\. \d+/.test(row),name)
  assert(new RegExp('\\b'+name+'\\b').test(codes),name)
  checked++
 }
}
for(const name of JSON.parse(contents('comparator.json')).theorem_names.slice(2)){
 assert(contents('TargetTests.lean').includes(name+' '),name)
 assert(table.split('\n').some(l=>l.includes('['+name+']')&&l.includes('TargetTests.lean#L')),name)
}
console.log('PASS source passages and tests for',checked,'new public library theorems and 3 new ATG targets')
for(const [,label,file,line] of table.matchAll(/\[([\w.']+)\]\(([\w/]+\.lean)#L(\d+)\)/g)){
 const actual=contents(file).split('\n')[Number(line)-1]
 const name=label==='solution'?table.split('\n').find(l=>l.includes('(Solution.lean#L'+line+')')).match(/\[ATG\.(\w+)\]/)[1]:label.split('.').at(-1)
 assert((actual.includes('theorem '+name+' ')||actual.endsWith('theorem '+name))||actual.includes('def '+name+' '),label+' anchor mismatch')
}
console.log('PASS all Lean line references in ANCHORS.md')
const hdr=contents('audit/headers.log')
for(const [label,count,priv] of [['Solution',5,0],['Challenge',5,0],['Library',130,3]]){
 const digest=contents('audit/export-'+label.toLowerCase()+'.log').match(/Export SHA256: ([0-9A-F]{64})/)[1]
 assert(hdr.includes('PASS '+label+' '+digest+'\nMatched '+count+' explicit declaration headers, including '+priv+' private headers\nAxiom declarations in export: '+[...allowed].sort().join(', ')))
}
console.log('PASS recorded headers for 130 library declarations and both five-theorem exports')

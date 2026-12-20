import pair from '../../../research/brainfreeze-weight-repacking/receipts/paired.json' with { type: 'json' }

export const group = value => new Intl.NumberFormat('en-US').format(value)
export const original = pair.reference_S
export const limit = Math.floor(original*99/100)
export const onePercent = original-limit
export const remaining = pair.fixed_payload_total-limit
export const saving = pair.paired_saving_B
const change = pair.release_parts.model.bytes - pair.local_parts.model.bytes
const unaltered = pair.payload.bytes
const impact = [
  ['Compressor model',change],
  ['Archive model',change],
  ['Compressor code',-pair.encoder_program_delta],
  ['Decoder code',-pair.decoder_program_delta],
]
export const rows = impact.map(([label,bytes],i) => {
  const before=impact.slice(0,i).reduce((sum,[,n])=>sum+n,0)
  return {label,bytes,before,after:before+bytes}
})
export const stages = [
  ['Original release',0,'We start with Riley Leff’s released compression program and archive.'],
  ['One copy',rows[0].after,'Replacing the model in the compression program saves '+group(change)+' bytes. The archive still has its original copy.'],
  ['Both copies',rows[1].after,'Replacing the archive’s copy doubles the saving. Both programs now need code to read the new format.'],
  ['Compressor code',rows[2].after,'The extra loader code in the compression program uses '+group(pair.encoder_program_delta)+' bytes of that saving.'],
  ['After both loaders',rows[3].after,'The decoder inside the archive also grows, by '+group(pair.decoder_program_delta)+' bytes. The compressed text and its header still take '+group(unaltered)+' bytes.'],
].map(([label,delta,description])=>({label,delta,description,total:original-delta}))

export const files = [
  ['Program',pair.release_compressor.bytes,pair.local_compressor.bytes],
  ['Archive',pair.release_archive.bytes,pair.fixed_payload_archive.bytes],
  ['Arguments',pair.argument_bytes,pair.argument_bytes],
  ['Total',original,pair.fixed_payload_total],
]

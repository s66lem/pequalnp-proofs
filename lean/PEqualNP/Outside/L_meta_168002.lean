import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168002_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_168002_aux

theorem PEqualNP.Outside.L_meta_168002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743343565111108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_168002_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168002_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩

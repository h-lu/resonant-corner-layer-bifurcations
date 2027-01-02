module
public import Resonant.Physical.Space
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.LinearIsometry

/-! Rellich compactness with the unmodified physical norm and physical measure. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N}

theorem compact_J (hd : Geometry d) : IsCompactOperator (J hd) := by
  let e := identify hd.nontrivialDim
  have hl := lipschitz hd e one_pos
  have h := Wkp.isCompactOperator_lowerOrderL_of_isLipschitzDomainWith_image
    (p := 2) (Ω := hd.openSet) e hl hd.bounded 0
  have he : J hd = Wkp.lowerOrderL (mu := volume) (Omega := hd.openSet) (p := 2) 0 := by
    ext1 u
    exact (J_val u).trans ((Wkp.lowerOrderL_apply (mu := volume) (Omega := hd.openSet)
      (p := 2) 0 u).trans (Wkp.lowerOrder_zero u)).symm
  rw [he]
  exact h

theorem compact_embedding (hd : Geometry d) : CompactEmbedding d := by
  intro f hf
  choose u hu using fun i => represent hd (hf i).1
  have hb (i) : ‖u i‖ ≤ 1 := by
    have h := (hf i).2
    rw [← (hu i).norm] at h
    nlinarith
  obtain ⟨w,σ,hσ,hw⟩ := (compact_J hd).exists_subseq_tendsto hb
  refine ⟨σ,hσ,w,Lp.memLp _,?_⟩
  have he (i) : norm₂ d ((f (σ i)).val - w) = ‖J hd (u (σ i)) - w‖ := by
    rw [J_val]
    exact norm_delta (U := W1p.value (u (σ i))) (W := w) (hu _).1 EventuallyEq.rfl
  simp_rw [he]
  simpa using (hw.sub (tendsto_const_nhds (x := w))).norm

end Corner.Physical

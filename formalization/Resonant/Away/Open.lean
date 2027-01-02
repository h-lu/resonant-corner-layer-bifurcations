module
public import Resonant.Away.Branch

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}
variable {M : ℕ} {θ : ℝ} {P' : Set (E N) → Family N}
variable {B : Base N} {u v w : X B}


/-- The physical eigenvalue equation in the fixed space of continuous traces. -/
def pencil (h : ℝ) (u : X B) (b : ℝ) : X B →L[ℝ] X B :=
  L (h^3) u - (b*h) • S B

lemma pencil_zero {b : ℝ} :
    pencil h u b v = 0 ↔ Acts h u v (b • v) := by
  rw [pencil,sub_apply,smul_apply,
    sub_eq_zero,Acts,map_smul,smul_smul,mul_comm h]

lemma pencil_inv {φ : Field N} {b : ℝ} (hh : 0 < h) (hf : ClassicalField B.d φ)
    (hu : Realizes B φ u) (hb : ¬ Level B.d h φ b) : (pencil h u b).IsInvertible := by
  apply fredholm0 (pow_pos hh 3)
  · have hc := (from_S (V (h^3) u) (ContinuousLinearMap.id ℝ (X B))).neg.sub
      ((S_compact B).smul (b*h))
    convert hc using 1
    ext v
    simp only [pencil,sub_apply,smul_apply,
      L_apply,ContinuousLinearMap.id_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply]
    abel_nf
  obtain ⟨A⟩ := resolution B hh hf
  rw [show u = A.base from ContinuousMap.ext fun x => (hu x).symm]
  intro w hw
  apply A.total
  intro i
  have he := A.diagonal (pencil_zero.mp hw) i
  rw [map_smul,smul_eq_mul] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left fun he' => hb (he' ▸ ⟨_,A.mode i⟩)

lemma no_level {φ : Field N} {b : ℝ} (hh : 0 < h) (hu : Realizes B φ u)
    (hi : (pencil h u b).IsInvertible) : ¬ Level B.d h φ b := by
  rintro ⟨ψ,hψ⟩
  let w := res B (classical_cont hψ.1)
  have hw : Realizes B ψ w := fun _ => rfl
  have he : pencil h u b w = 0 :=
    pencil_zero.mpr (Acts.of_classical hh hψ.1 hu hw fun x hx => hψ.2.2 x hx)
  have hn : pair B w w = 1 := (pair_rep hw hw).trans hψ.2.1
  obtain ⟨e,he'⟩ := hi
  rw [← he'] at he
  have hw0 : w = 0 := e.injective (he.trans (map_zero _).symm)
  simp [hw0] at hn

lemma trace_cont (B : Base N) (hs : SmoothN B.d U) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousAt (fun t => trace B (U t)) h := by
  filter_upwards [hs,(eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr
    (Zoom.smoothN hs)] with h hh hc
  have hr := hc.self_of_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := close_two (B := B) hε hr.1 (hc.mono fun _ hi => hi.1) (fun _ _ => rfl) hh.2
  filter_upwards [hc,hd] with t ht hd'
  simp only [trace,dite_eq_left ht.2,dite_eq_left hr.2]
  exact close_dist (B := B) hε (classical_cont ht.1) (classical_cont hr.1) hd'


lemma pencil_cont {z : ℝ → X B} (hz : ContinuousAt z h) (hh : 0 < h) (b L' : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => pencil p.1 (z p.1) (p.1^L'*p.2)) (h,b) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => z p.1) (h,b) := hz.comp continuousAt_fst
  have hp : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ L') (h,b) :=
    continuousAt_fst.rpow_const (Or.inl hh.ne')
  have hv : ContinuousAt (fun p : ℝ × ℝ => V (p.1^3) (z p.1)) (h,b) := by
    unfold V
    exact ((continuousAt_fst.pow 3).smul continuousAt_const).sub
      ((continuousAt_const (y := (2:ℝ))).smul (hc.sub continuousAt_const))
  have hm : ContinuousAt (fun p : ℝ × ℝ =>
      ContinuousLinearMap.mul ℝ (X B) (V (p.1^3) (z p.1))) (h,b) :=
    (ContinuousLinearMap.mul ℝ (X B)).continuous.continuousAt.comp hv
  have hL : ContinuousAt (fun p : ℝ × ℝ => L (p.1^3) (z p.1)) (h,b) :=
    ((continuousAt_fst.pow 3).smul (continuousAt_const (y := ContinuousLinearMap.id ℝ (X B)))).sub
      ((continuousAt_const (y := S B)).clm_comp hm)
  exact hL.sub (((hp.mul continuousAt_snd).mul continuousAt_fst).smul continuousAt_const)

lemma all_inv {z : ℝ → X B} (hz : ContinuousAt z h) (hh : 0 < h)
    (he : ∀ b ∈ Icc (-1:ℝ) 1, (pencil h (z h) (h^L'*b)).IsInvertible) :
    ∀ᶠ t in 𝓝 h, ∀ b ∈ Icc (-1:ℝ) 1, (pencil t (z t) (t^L'*b)).IsInvertible := by
  let F := fun p : ℝ × ℝ => pencil p.1 (z p.1) (p.1^L'*p.2)
  let A := {p : ℝ × ℝ | (F p).IsInvertible}
  have hi : ({h} : Set ℝ) ×ˢ Icc (-1:ℝ) 1 ⊆ interior A := by
    rintro ⟨t,b⟩ ⟨ht,hb⟩
    have ht' : t = h := ht
    subst t
    rw [mem_interior_iff_mem_nhds]
    have hF : ContinuousAt F (h,b) := pencil_cont hz hh b L'
    have hi : (F (h,b)).IsInvertible := he b hb
    exact hF.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hi)
  obtain ⟨V,W,ho,_,hv,hw,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hi
  filter_upwards [ho.mem_nhds (hv (mem_singleton h))] with t ht b hb
  exact (show (t,b) ∈ A from interior_subset (hsub ⟨ht,hw hb⟩))


lemma gap_near (B : Base N) (hs : SmoothN B.d U) (L' : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Gap B.d h (U h) (h^L') →
      ∀ᶠ t in 𝓝 h, Gap B.d t (U t) (t^L') := by
  filter_upwards [eventually_mem_nhdsWithin,trace_cont B hs,
    (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr (Zoom.smoothN hs)]
      with h hh hc hr hg
  change 0 < h at hh
  let z := fun t => trace B (U t)
  have hi (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) : (pencil h (z h) (h^L'*b)).IsInvertible := by
    refine pencil_inv hh hr.self_of_nhds.1 (trace_eq B hr.self_of_nhds.2) ?_
    intro he
    apply (hg _ he).not_ge
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh _)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr hb)
  have he := all_inv (z := z) (L' := L') hc hh hi
  filter_upwards [he,hr,Ioi_mem_nhds hh] with t ht htr hp b hb
  by_contra! hl
  have ha := Real.rpow_pos_of_pos (show 0 < t from hp) L'
  have hm : b / t^L' ∈ Icc (-1:ℝ) 1 := abs_le.mp (by
    rw [abs_div,abs_of_pos ha,div_le_one ha]; exact hl)
  have hinv := ht _ hm
  rw [mul_div_cancel₀ _ ha.ne'] at hinv
  exact no_level hp (trace_eq B htr.2) hinv hb

end Corner.Away

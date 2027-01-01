module
public import Resonant.Cubic.Projection

/-! Lemma 10.2 with the paper's quantitative margin. -/
public noncomputable section
namespace Corner
open MeasureTheory Tangential.LineForm Energy Corner.Cubic
open scoped RealInnerProductSpace
set_option autoImplicit false

theorem cubicSign (v : Normal) (hv : Calibrated v) : NormalSign v := by
  classical
  obtain ⟨B,d,hs⟩ := shift hv.lower
  let f : Line := fun t => v.φ t ^ 2
  have hc : Continuous f := hv.smooth.continuous.pow 2
  have hi : MemLp f 2 volume := (hv.tail.value.pow (by decide : 0 < 2)).mem hc
  let F : H := hi.toLp f
  let P : H := hv.mode.mem.toLp v.φ
  have hf : ⇑F =ᵐ[volume] fun t => v.φ t ^ 2 := hi.coeFn_toLp
  have hp : ⇑P =ᵐ[volume] v.φ := hv.mode.mem.coeFn_toLp
  have exist (t : ℝ) (ht : 0 ≤ t ∧ t ≠ 1) :
      ∃ u : graph B, Forced u (d-t*v.a) F ∧ ShiftedSolve v.lower f (rep u) (t*v.a) := by
    obtain ⟨u,hu,he,_⟩ := solve hs (hv.no_level ht.1 ht.2) hc hi
    exact ⟨u,hu,he⟩
  let u (t : ℝ) := if ht : 0 ≤ t ∧ t ≠ 1 then (exist t ht).choose else 0
  have data (t : ℝ) (ht : 0 ≤ t) (hne : t ≠ 1) :
      Forced (u t) (d-t*v.a) F ∧ ShiftedSolve v.lower f (rep (u t)) (t*v.a) := by
    unfold u
    rw [dite_eq_left (And.intro ht hne)]
    exact (exist t ⟨ht,hne⟩).choose_spec
  refine ⟨q_pos hv,fun t => ⟪F,J B (u t)⟫,fun t ht hne => ?_,?_⟩
  · have h := (data t ht hne).2
    exact ⟨_,h,hi.integrable_mul h.mem,inner_ae hf (rep_ae _)⟩
  · have h₀ := (data 0 le_rfl (by norm_num)).1
    rw [zero_mul] at h₀
    have h := projection_bound hv hs hf hp h₀ (data 4 (by norm_num) (by norm_num)).1
    have hp' : ⟪P,P⟫ = 1 := by
      rw [inner_ae hp hp]
      simp only [← sq,hv.mode.2.2.1]
    have hf' : ⟪F,F⟫ = ∫ t, v.φ t ^ 4 := by
      rw [inner_ae hf hf]
      congr 1
      ext t
      ring
    rw [hp',hf'] at h
    apply (le_div_iff₀ (mul_pos (by norm_num) hv.a_pos)).mpr
    linarith [fourth hv]

end Corner

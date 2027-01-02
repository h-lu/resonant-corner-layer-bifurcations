module
public import Resonant.Outside.Interval

/-! Ordered barriers give a classical solution of the original equation. -/
public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {a b : ℝ} {l : Field N}
namespace Barriers
variable (s : Barriers d h a b l u)
include s

lemma within (hd : Geometry d) (f : H d) :
    ∀ᵐ x ∂volume.restrict d.Ω, J hd ((s.op hd).inv (s.T hd f)) x ∈ Icc (l x) (u x) := by
  let A := s.op hd
  have hl : ⇑(A.load s.low) ≤ᵐ[volume.restrict d.Ω] ⇑(s.T hd f) := by
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet,A.load_eq s.low,
      s.T_eq hd f] with x hx hl hm
    rw [hl,hm]
    apply le_trans _ (s.bounds (subset_closure hx) (f x)).1
    have he := s.sub x hx
    change 2*b*l x-h^3*Lap l x ≤ 2*b*l x+(d.q x)^2-(l x-d.p x)^2
    unfold Corner.F at he
    linarith
  have hu : ⇑(s.T hd f) ≤ᵐ[volume.restrict d.Ω] ⇑(A.load s.high) := by
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet,A.load_eq s.high,
      s.T_eq hd f] with x hx hu hm
    rw [hu,hm]
    apply (s.bounds (subset_closure hx) (f x)).2.trans
    have he := s.supersol x hx
    change 2*b*u x+(d.q x)^2-(u x-d.p x)^2 ≤ 2*b*u x-h^3*Lap u x
    unfold Corner.F at he
    linarith
  filter_upwards [A.compare hl,A.compare hu,A.realize s.low,A.realize s.high] with x hl hu he hf
  exact ⟨he.symm.trans_le hl,hu.trans_eq hf⟩

lemma weak (he : (s.op hd).inv (s.T hd (J hd z)) = z) :
    WeakLap z (fun x => ((J hd z x-d.p x)^2-(d.q x)^2)/h^3) := by
  let A := s.op hd
  let r := s.T hd (J hd z)
  have hm := s.within hd (J hd z)
  rw [he] at hm
  intro w
  have he' := A.solves r w
  rw [show A.inv r = z from he,A.eval,
    inner_ae (U := r) (W := J hd w) EventuallyEq.rfl EventuallyEq.rfl,Pairing] at he'
  have hg : (∫ x in d.Ω, ((J hd z x-d.p x)^2-(d.q x)^2)/h^3 * J hd w x) =
      ((∫ x in d.Ω, A.V x * J hd z x * J hd w x) - ∫ x in d.Ω, r x * J hd w x)/h^3 := by
    erw [← integral_sub (A.int z w) ((Lp.memLp r).integrable_mul (Lp.memLp _)),← integral_div]
    apply integral_congr_ae
    filter_upwards [s.T_eq hd (J hd z),hm] with x hx hl
    simp only [r,hx,clip,max_eq_left hl.1,min_eq_left hl.2,Pi.mul_apply,shifted]
    change _ = (2*b * J hd z x * _ - _)/h^3
    ring
  rw [hg]
  have hp := s.hp
  apply (mul_left_cancel₀ (pow_ne_zero 3 hp.ne'))
  rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 3 hp.ne'),mul_zero]
  change h^3 * _ + _ = _ at he'
  linarith

lemma solution (hd : Geometry d) : ∃ v, Solves d h v ∧ ∀ x ∈ d.closed, v x ∈ Icc (l x) (u x) := by
  obtain ⟨z,he⟩ := (s.op hd).fixed (s.T hd) (K := 2*b-2*a) (by linarith [s.ab])
    (show 2*b-2*a < 2*b by linarith [s.ap]) (s.lip hd)
  have hm := s.within hd (J hd z)
  rw [he] at hm
  obtain ⟨R,hR⟩ := hd.compact.exists_bound_of_continuousOn
    ((classical_cont s.low).abs.add (classical_cont s.high).abs)
  have hb : ∀ᵐ x ∂volume.restrict d.Ω, ‖J hd z x‖ ≤ R := by
    filter_upwards [ae_restrict_mem hd.isOpen.measurableSet,hm] with x hx h
    refine le_trans ?_ (hR x (subset_closure hx))
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    refine ⟨le_trans ?_ h.1,h.2.trans ?_⟩
    · exact neg_le.mpr ((neg_le_abs _).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)))
    · exact (le_abs_self _).trans
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _))
  let f := fun p : E N × ℝ => ((p.2-d.p p.1)^2-(d.q p.1)^2)/h^3
  have hs : Source d f := fun x hx t =>
    (((contDiffAt_snd.sub (((hd.mean_smooth x hx).of_le (by simp)).comp (x,t)
      contDiffAt_fst)).pow 2).sub ((((hd.gap_smooth x hx).of_le (by simp)).comp (x,t)
      contDiffAt_fst).pow 2)).div_const _
  obtain ⟨v,hv,hr,he'⟩ := regular hs hb (s.weak he)
  have heq := val hr
  have hl : l ≤ᵐ[volume.restrict d.Ω] v := (hm.and heq).mono fun _ h => h.1.1.trans_eq h.2
  have hu : v ≤ᵐ[volume.restrict d.Ω] u := (hm.and heq).mono fun _ h => h.2.symm.trans_le h.1.2
  refine ⟨v,⟨s.hp,hv,?_⟩,fun x hx =>
    ⟨le_closed hd (classical_cont s.low) (classical_cont hv) hl x hx,
      le_closed hd (classical_cont hv) (classical_cont s.high) hu x hx⟩⟩
  intro x hx
  rw [Corner.F,he' x hx,neg_mul]
  unfold f
  rw [mul_div_cancel₀ _ (pow_ne_zero 3 s.hp.ne')]
  ring

end Barriers
end Corner.Outside

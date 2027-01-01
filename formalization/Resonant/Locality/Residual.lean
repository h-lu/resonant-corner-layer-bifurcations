module
public import Resonant.Locality.Laplacian

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma defect_sub (hh : 0 < h) (hm : Mode d h (F h) b u) (hf : ContDiff ℝ ∞ f)
    (hx : x ∈ d.Ω) (e : Data N) (G : Family N) :
    defect e G h b (f*u) x = 0 - defect d F h b ((1-f)*u) x -
      (Z d F h x - Z e G h x) * u x * f x := by
  have h₁ := hm.1.1 _ (subset_closure hx)
  have hk : defect d F h b u x = 0 := by
    rw [defect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hm.2.2 x hx,sub_self]
  rw [defect_eq _ _ hh] at hk
  have ht : Lap (u-f*u) x = Lap u x - Lap (f*u) x :=
    h₁.laplacian_sub ((hf.contDiffAt.of_le (by simp)).mul h₁)
  rw [defect_eq _ _ hh,defect_eq _ _ hh,sub_mul (1:Field N),one_mul,ht]
  simp only [Pi.mul_apply,Pi.sub_apply]
  linear_combination hk

lemma defect_zero (hf : tsupport f ⊆ Ω) (hx : x ∉ Ω) (hh : 0 < h) :
    defect d F h b (f*g) x = 0 := by
  have hz := zero_near hf hx g
  rw [defect_eq _ _ hh,hz.eq_of_nhds,UC.lap_congr hz]
  simp [Lap,show (0:Field N) = fun _ => 0 from rfl,InnerProductSpace.laplacian_const]

lemma defect_cont (B : Base N) (hu : ClassicalField B.d (F h)) (hg : ClassicalField B.d g) (b : ℝ) :
    ContinuousOn (defect B.d F h b g) B.d.closed :=
  (cont_P B h hu hg).sub (continuousOn_const.smul (classical_cont hg))

namespace Bridge
variable (L : Bridge v B B' D U V F G S a) (M : Wave R v B D U F S a α Y)
include L M

lemma defect_flat (hf : SliceCut B.d D b c f) :
    FlatOnSet R (fun _ => B'.d.closed)
      (fun i => defect B'.d G (R.h i) (α i) (f*Y i)) := by
  let T := B.d.Ω ∩ B'.d.closed
  have h₁ : T ⊆ B.d.Ω := inter_subset_left
  have h₂ : T ⊆ B'.d.closed := inter_subset_right
  have hh := (L.z_match M (h₁.trans subset_closure) h₂).mul (fixed_bound hf.abs R T)
  have hl := ((Cost.zero (Y := ℝ) (onSet R T) true).sub (M.lost_defect hf h₁)).sub hh
  intro K
  filter_upwards [on_iff.mp (hl K),R.pos,M.event] with i hi hp hm x hx
  by_cases he : x ∈ B.d.Ω
  · rw [defect_sub hp hm.2 hf.reg he]
    exact hi _ ⟨he,hx⟩
  rw [defect_zero (hf.support L.left.label) he hp,abs_zero]
  positivity

lemma residual (hf : SliceCut B.d D b c f) (hs : tsupport f ⊆ B'.d.Ω) :
    Cost R true (fun i => sample B' (defect B'.d G (R.h i) (α i) (f*Y i))) := by
  refine cost_of_flat ?_ (L.defect_flat M hf)
  filter_upwards [L.right.regular M.along,M.reg.int] with i hi hu
  have hh := transfer_classical B' hf.reg (hf.support L.left.label) hs hu
  exact read_sample B' (defect_cont B' hi.1 hh.2 _)

end Bridge

end Corner.Locality

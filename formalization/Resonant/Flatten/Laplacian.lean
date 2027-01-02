module
public import Resonant.Flatten.Chart

/-! The PDE solves for the missing Hessian entry with a positive
coefficient. The chart drift (the vector Laplacian of F) is retained. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {s : ℝ} {V f : Field N} {Ω : Set (E N)} {F Φ : E N → E N}
open Physical

def rest (e : E N) (f : Field N) (F Φ : E N → E N) (x : E N) :=
  ∑ i : Fin N, (diagonal e f x (fderiv ℝ F (Φ x) (standard i)) +
    fderiv ℝ f x (fderiv ℝ (fderiv ℝ F) (Φ x) (standard i) (standard i)))

def missing (e : E N) (f V : Field N) (F Φ : E N → E N) (x : E N) :=
  (V (Φ x) * f x - rest e f F Φ x) / factor e (fderiv ℝ F (Φ x))

namespace Chart
variable (c : Chart Ω e r F Φ)
include c

lemma lap_comp (hx : x ∈ ball 0 r) (hf : ContDiffAt ℝ 2 f x) :
    Lap (f ∘ F) (Φ x) =
      rest e f F Φ x + factor e (fderiv ℝ F (Φ x)) * Hess f x e e := by
  have hf' : ContDiffAt ℝ 2 f (F (Φ x)) := by rwa [c.inv hx]
  rw [lap_hess,rest,factor,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hess_chain ((c.forward _ (ball_subset_closedBall hx)).of_le (by decide)) hf',c.inv hx,
    diagonal_eq e hf]
  ring

lemma rest_cont (hf : ContDiffOn ℝ 1 f (ball 0 r)) (ht : TangentC1 e r f) :
    ContinuousOn (rest e f F Φ) (ball 0 r) :=
  continuousOn_finsetSum _ fun _ _ =>
    (diagonal_cont c.unit ht (c.d_cont.clm_apply continuousOn_const)).add
      ((c1_fderiv (O := B N r) hf).clm_apply
        ((c.d2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const))

lemma missing_cont (hf : ContDiffOn ℝ 1 f (ball 0 r)) (ht : TangentC1 e r f)
    (hv : ContinuousOn (V ∘ Φ) (ball 0 r)) :
    ContinuousOn (missing e f V F Φ) (ball 0 r) :=
  ((hv.mul hf.continuousOn).sub (c.rest_cont hf ht)).div (factor_cont c.d_cont e)
    (fun _ hx => (factor_pos c.unit (c.d_surj hx)).ne')

lemma missing_eq (hc : ContDiffOn ℝ 2 f (upper e r : Set (E N)))
    (hp : ∀ y ∈ Φ '' (upper e r : Set (E N)), Lap (f ∘ F) y = V y * (f ∘ F) y)
    (x) (hx : x ∈ upper e r) : Hess f x e e = missing e f V F Φ x := by
  have h := hp _ (mem_image_of_mem Φ hx)
  rw [c.lap_comp hx.1 (hc.contDiffAt ((upper e r).isOpen.mem_nhds hx)),
    Function.comp_apply,c.inv hx.1] at h
  rw [missing,eq_div_iff (factor_pos c.unit (c.d_surj hx.1)).ne',mul_comm]
  linarith

lemma upper_classical {g : Field N} (hg : ContDiffOn ℝ 2 g Ω)
    (he : EqOn f (g ∘ Φ) (upper e r : Set (E N))) :
    ContDiffOn ℝ 2 f (upper e r : Set (E N)) := by
  refine (hg.comp ?_ c.maps).congr he
  exact fun x hx => ((c.reverse x (ball_subset_closedBall hx.1)).of_le (by decide)).contDiffWithinAt

lemma upper_pde {g : Field N} (ho : IsOpen Ω)
    (hp : ∀ y ∈ Ω, Lap g y = V y * g y)
    (he : EqOn f (g ∘ Φ) (upper e r : Set (E N))) :
    ∀ y ∈ Φ '' (upper e r : Set (E N)), Lap (f ∘ F) y = V y * (f ∘ F) y := by
  intro y hy
  have h : f ∘ F =ᶠ[𝓝 y] g := by
    filter_upwards [(c.image_upper.symm ▸ ho.inter c.open_image :
      IsOpen (Φ '' (upper e r : Set (E N)))).mem_nhds hy] with z hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [Function.comp_apply,c.inv hx.1,he hx]
    rfl
  rw [Lap,(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds,h.eq_of_nhds]
  exact hp _ (image_subset_iff.mpr c.maps hy)

lemma reflected_classical {w : W (B N r)} {g : Field N}
    (ho : IsOpen Ω) (hv : ContinuousOn (V ∘ Φ) (ball 0 r))
    (hc : ContDiffOn ℝ 2 g Ω) (hp : ∀ y ∈ Ω, Lap g y = V y * g y)
    (hw : Twice w) (hg : LocHalf (B N r) (preciseGrad w)) (ht : TangentC1 e r (precise w))
    (hf : IsEvenOn e r (precise w)) (he : EqOn (precise w) (g ∘ Φ) (upper e r : Set (E N))) :
    ContDiffOn ℝ 2 (precise w) (ball 0 r) := by
  have h := c.upper_classical hc he
  exact recover_c2 c.unit hg hw hf ht h (c.missing_cont (precise_smooth hg).1 ht hv)
    (c.missing_eq h (c.upper_pde ho hp he))

end Chart
end Corner.Flatten

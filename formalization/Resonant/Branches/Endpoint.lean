module
public import Resonant.Branches.Roots

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma nondegenerate (ht : |t| < h^q) (hx : |x| < h^T)
    (hy : (localChart B U j h K F W).Y t x = 0)
    (hm : (localChart B U j h K F W).m t = 0)
    (hn : deriv (localChart B U j h K F W).m t ≠ 0) :
    let w := deriv (stateAt B U h W t) x
    let u := stateAt B U h W t x
    Folds.L ((timeH h t)^3) u w = 0 ∧ pair B w (w*w) ≠ 0 ∧
      Folds.speed ((timeH h t)^3) u w ≠ 0 := by
  let χ := localChart B U j h K F W
  have he : ∀ᶠ y in 𝓝 x, eqn ((timeH h t)^3) (stateAt B U h W t y) 0 =
      (χ.Y t y)^2 • mark B F h t := by
    filter_upwards [continuousAt_id.abs.eventually (Iic_mem_nhds hx)] with y hy
    rw [s.equation (x := y) ht.le hy,hm,zero_add]
  have hs := s.state_x ht.le hx
  have hc := s.coord_x ht.le hx.le
  have hw := tangent (hs.differentiableAt (by simp)) (hc.1.differentiableAt (by simp)) he
  rw [hy,mul_zero,zero_mul,zero_smul] at hw
  have hz := s.pairing_ne ht.le hx hw
  refine ⟨hw,(vertical hs hc.1 he hy hc.2.ne' hz).2,?_⟩
  apply horizontal ((s.state_t ht hx.le).differentiableAt (by simp))
    ((s.mark_reg ht).differentiableAt (by simp))
    (((time_smooth h).pow 3).differentiable (by simp) t)
    ((s.data.complete ht.le).smooth.differentiableAt (by simp))
    ((s.coord_t ht.le hx.le).differentiableAt (by simp)) _ hy hm hn hw hz
  exact (continuousAt_id.abs.eventually (Iic_mem_nhds ht)).mono fun _ hu => s.equation hu hx.le

lemma fold (ht : |t| ≤ h^p) (hm : (localChart B U j h K F W).m t = 0)
    (hn : deriv (localChart B U j h K F W).m t ≠ 0) :
    Fold B.d (timeH h t) ((localChart B U j h K F W).u t 0) := by
  have hy : (0:ℝ)^2 = -(localChart B U j h K F W).m t := by rw [hm]; norm_num
  have hq := ht.trans_lt s.room
  have hx := s.root_x hq.le hy
  obtain ⟨hw,hc,hv⟩ := s.nondegenerate hq hx.1 hx.2.1 hm hn
  have hz := (s.signed hq.le hy).2
  rw [ite_eq_left rfl] at hz
  exact fold_of_kernel (s.solves hq.le hy) (state_real (s.data.graph hq.le hx.1.le)) hz hw hc hv

lemma folds (hb : Peak (localChart B U j h K F W).m (h^p) b)
    (hf : 0 < (localChart B U j h K F W).m b) :
    let χ := localChart B U j h K F W
    TwoFolds B.d h (h^p) χ.m χ.u := by
  obtain ⟨l,u,hg,_⟩ := s.shape.gap hb hf
  have ⟨hl,hl',hu,h₁,h₂,h₃,h₄,_⟩ := hg
  exact ⟨l,u,hg,s.fold (abs_lt.mpr ⟨hl,hl'.trans hu⟩).le h₁ h₃.ne',
    s.fold (abs_lt.mpr ⟨hl.trans hl',hu⟩).le h₂ h₄.ne⟩

end Local

end Corner.Turning

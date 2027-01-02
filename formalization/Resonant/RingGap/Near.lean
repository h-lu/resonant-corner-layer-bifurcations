module
public import Resonant.RingGap.Reference

@[expose] public noncomputable section
namespace Corner.RingGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
variable {Y₀ : ℕ → Field N} {ξ : ι → X B} {ρ : ι → ℕ} {hh : Down H}

lemma Packet.near (M : Packet B R D V L Φ α Ψ) (hV : Reference v B.d D V)
    (hv : Calibrated v) (hl : Label B.d D)
    (hc : Cost R true (fun i => level B V (I i) (R.h i))) (ha : Cost R true α)
    (hz : ∀ᶠ i in R.l, Center B V (R.h i) (I i) L γ (ξ i))
    (hp : ∀ᶠ i in R.l, 0 ≤ pair B (ξ i) (sample B (Ψ i))) :
    Cost R true (fun i => sample B (Ψ i) - ξ i) := by
  obtain ⟨ε,he,hs⟩ := interval B hV.1
  have hw := hV.2.2.1
  have hξ := center_bound hs he hw hc hz
  have hψ := M.modes hV
  have hd := ((mult_cost ha hψ).add (M.error_cost hV hv hl)).smul (inv_sq R)
  refine almost_line hs he hw hξ hψ (mult_cost (reduced_center hc) hξ) hd hz ?_
  filter_upwards [hz,hp,M.event] with i hi h₁ h₂
  refine ⟨hi.mode.fixed,?_,sample_unit B h₂.2.2,h₁⟩
  rw [hi.reg.potential,acts_iff hi.reg.pos,smul_inv_smul₀ (pow_ne_zero _ hi.reg.pos.ne')]
  exact action hi.reg h₂.1.reg h₂.2.2

lemma signed (hm : Mode B.d h g b ψ) (z : X B) :
    ∃ φ, Mode B.d h g b φ ∧ 0 ≤ pair B z (sample B φ) := by
  rcases le_total 0 (pair B z (sample B ψ)) with h|h
  · exact ⟨ψ,hm,h⟩
  refine ⟨(-1:ℝ) • ψ,(sign_mode hm (show |(-1:ℝ)| = 1 by norm_num)).1,?_⟩
  rw [sample_scale _ (classical_cont hm.1),map_smul,smul_eq_mul,neg_one_mul]
  exact neg_nonneg.mpr h

lemma norm_eq (hr : Realizes B φ w) : norm₂ B.d φ = ‖emb B w‖ := by
  rw [norm₂,← pair_rep hr hr,pair_self,Real.sqrt_sq (norm_nonneg _)]


end Corner.RingGap

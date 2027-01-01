module
public import Resonant.GroundForm.Differentiation

@[expose] public noncomputable section
namespace Corner.GroundForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
variable {F G : Strip.Field} {d₁ d₂ : ℝ → ℂ} {U V : Line} {p₀ : Plane} {y₁ y₂ : Meridian.H}

lemma on_tensor (hF : Slab h F) (hu : Carrier.Radial U) (hv : Carrier.Radial V)
    (hd : Carrier.Circular d₁) :
    (bracket (tensor U d₁) (asWave (alongX F) * tensor V d₁)).re =
      -2 * (bracket (tensor U d₁) (asWave F * tensor V (deriv d₁))).re := by
  have hl := Carrier.tensor_ok hu hd
  have hr := Carrier.tensor_ok hv hd
  have hm := mul_rapid hF.rapid hr
  have he := parts_x hl hm
  have hf := dx_rapid hl
  rw [Carrier.tensor_x _ hd] at he hf
  rw [dx_product hF hv hd,Quartic.bracket_add hl
    (mul_rapid (tangential hF).rapid hr) (mul_rapid hF.rapid (Carrier.tensor_ok hv hd.first)),
    ← Quartic.bracket_conj hm hf,interchange] at he
  have ht := congrArg Complex.re he
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at ht
  linarith only [ht]

lemma pair_entry (hg : Good F) (hd : Carrier.Circular d₁)
    (hr : Rep (J S.A f) (tensor (S.L.φ 0) d₁)) (i j : Axis) :
    energy (entry S F i j) f = period *
      (bracket (tensor (radial S i) (circle d₁ i))
        (asWave F * tensor (radial S j) (circle d₁ j))).re := by
  rw [energy,entry_pair,(tensor_slot hd hr i).scalar (hg.rep (tensor_slot hd hr j)),
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma parts (hF : Slab h F) (hf : f ∈ GroundBand.first S) (hi : i ≠ 2) :
    energy (entry S (alongX F) i 0) f = -2 * energy (entry S F i 2) f := by
  obtain ⟨d,hd,hr⟩ := separated hf
  rw [pair_entry (tangential hF).good hd hr,pair_entry hF.good hd hr]
  simp only [circle,ite_eq_right hi,show (0 : Axis) ≠ 2 by decide,↓reduceIte]
  change period * (bracket (tensor (radial S i) d)
    (asWave (alongX F) * tensor (S.L.φ 0) d)).re = _
  rw [on_tensor hF (radial_ok S i) (show Carrier.Radial (S.L.φ 0) from radial_ok S 0) hd,
    mul_left_comm]
  rfl

lemma transpose (hg : Good F) (i j : Axis) (u w : graph S.A) :
    ⟪entry S F i j u,w⟫_ℂ = ⟪u,entry S F j i w⟫_ℂ := by
  rw [entry_pair,← hg.symm]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

lemma swap (hg : Good F) (i j : Axis) (f : graph S.A) :
    energy (entry S F i j) f = energy (entry S F j i) f := by
  rw [energy,energy,← transpose hg,← inner_conj_symm (𝕜 := ℂ) (entry S F j i f) f,Complex.conj_re]

end Corner.GroundForm

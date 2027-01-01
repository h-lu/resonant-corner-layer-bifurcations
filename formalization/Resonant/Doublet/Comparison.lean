module
public import Resonant.Doublet.Shape

@[expose] public noncomputable section
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}

open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}
variable {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U V : ℝ → Line}
variable {p₁ : Ripple.Window v M} {i₀ j₀ : Axis}


def Accurate (p : Ripple.Window v M) (y : graph S.A) (X : ℂ × ℂ) (d : ℝ) :=
  ‖X‖ ≤ 4 ∧ ∀ i, ‖jet S p.h i y - rep (shape p X i)‖ ≤ d*p.h

lemma compare (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hg : rapidWave g) (hf : rapidWave f) (p : Ripple.Window v M)
    (hh : ∀ i, Flux.Major (Flux.part p.h g i - leading p i) (C*p.h))
    (hn : Near M S p.h d hf hg) :
    ∃ X, Accurate p (Meridian.lift S hf) X (constant M * d + 8*C*Flux.baseSize) := by
  obtain ⟨X,hX,he⟩ := hn
  refine ⟨X,hX,fun i => ?_⟩
  let Y := mix (Meridian.lift S hg) (Meridian.lift S (star_rapid hg)) X
  have hu := (jet_bound hm p.pos.le (Y-Meridian.lift S hf) i).trans
    (mul_le_mul_of_nonneg_left he (constant_pos hm).le)
  rw [map_sub,norm_sub_rev] at hu
  have hr := (jet_mix S p.h i hg X).sub (read (Meridian.mem (shape_ok hv hm hb p X i)))
  rw [shape,blend_sub] at hr
  have ht := (blend_bound hX (hh i)).bound hr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (jet S p.h i Y) _).trans
    ((add_le_add hu ht).trans_eq (by ring))

theorem comparison (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (hs : S.L.potential = v.lower)
    (L : Levels) (c C : ℝ) (hp : 0 < c) :
    ∃ d > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ H : BandAt v M S L c C h,
      ∀ n, ∀ hn : NearEnergy v M L c h n 0, ∀ σ f, ∀ hf : CMode v M h 0 (L h n 0 σ) f,
        ∃ X, Accurate (H.point hn) (Meridian.lift S hf.1) X d := by
  obtain ⟨U,V,hc⟩ := Envelope.plane hv hd hD hm
  obtain ⟨A,hA,ha⟩ := leading_error hv hm.1 hc
  obtain ⟨B,hB,hb⟩ := proximity hv hm.1 hc (Envelope.first_symbol hv hd hD hm)
    (Shear.entries hv hd hD hm hs) L c C hp
  have h₁ := constant_pos hm.1
  have h₂ := Flux.base_pos
  refine ⟨constant M * B + 8*A*Flux.baseSize,by positivity,?_⟩
  filter_upwards [hb] with h hh H n hn σ f hf
  exact compare hv hm.1 hc.beta (Ripple.wave_ok hv hm.1 hc _) hf.1 (H.point hn)
    (ha _) (hh H n hn σ f hf)


end Corner.Doublet

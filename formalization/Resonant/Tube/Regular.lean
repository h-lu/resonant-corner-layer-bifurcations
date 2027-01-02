module
public import Resonant.Tube.Patch

@[expose] public noncomputable section
namespace Corner.Tube
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N n : ℕ} {d : Data N} {x y z u e : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {I : Set ℝ} {ξ η : E n} {A : E n →ₗ[ℝ] E N}
  {Φ : E n → E N} {v : Model n}
open RefBuild
variable {Ψ : E N → E n} {W : Set (E n)}

lemma derivative_inj {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {g : Y → X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (he : ∀ᶠ z in 𝓝 x, g (f z) = z) : Function.Injective (fderiv ℝ f x) := by
  have he' : g ∘ f =ᶠ[𝓝 x] id := he
  have h := he'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hg hf,fderiv_id] at h
  exact (show Function.LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x) from fun z =>
    DFunLike.congr_fun h z).injective

def read (T : Collar d) (Ψ : E N → E n) (x : E N) : Model n :=
  WithLp.toLp 2 (T.ρ x, Ψ (T.π x))

def box (I : Set ℝ) (W : Set (E n)) : Set (Model n) :=
  WithLp.ofLp ⁻¹' (I ×ˢ W)

namespace Patch
variable (P : Patch d Φ Ψ W)
include P

lemma inj : InjOn Φ W :=
  (show LeftInvOn Ψ Φ W from fun _ hx => (P.inverse _ hx).self_of_nhds).injOn

lemma inj_diff (h : ξ ∈ W) : Function.Injective (fderiv ℝ Φ ξ) :=
  derivative_inj (P.surface _ h).reg (P.back _ h) (P.inverse _ h)

lemma undo (T : Collar d) (hv : v.snd ∈ W) (ht : |v.fst| < T.R) :
    ∀ᶠ w in 𝓝 v, read T Ψ (lift d Φ w) = w := by
  have hc : Tendsto (WithLp.snd : Model n → E n) (𝓝 v) (𝓝 v.snd) :=
    (horizontal n).continuous.tendsto _
  have he : ∀ᶠ w in 𝓝 v, |w.fst| < T.R :=
    (vertical n).continuous.abs.continuousAt.eventually (gt_mem_nhds ht)
  filter_upwards [hc.eventually (P.surface _ hv).near,hc.eventually (P.inverse _ hv),he]
    with w hw hi hp
  obtain ⟨h₁,h₂⟩ := T.inverse _ hw _ hp
  rw [read,lift,h₁,h₂,hi]
  exact WithLp.toLp_ofLp ..

lemma lift_inj (T : Collar d) (hi : ∀ t ∈ I, |t| < T.R) :
    InjOn (lift d Φ) (box I W) :=
  (show LeftInvOn (read T Ψ) (lift d Φ) (box I W) from fun _ hx =>
    (P.undo T hx.2 (hi _ hx.1)).self_of_nhds).injOn

lemma lift_inj_diff (hd : Geometry d) (T : Collar d) (hv : v.snd ∈ W) (ht : |v.fst| < T.R) :
    Function.Injective (fderiv ℝ (lift d Φ) v) := by
  have he := (P.surface _ hv).mem
  have hx : lift d Φ v ∈ region T := atR_mem hd he ht
  have h := T.local_info _ hx
  have hm : DifferentiableAt ℝ Ψ (T.π (lift d Φ v)) := by
    rw [lift,(T.inverse _ he _ ht).2]
    exact P.back _ hv
  have hr := (h.2.1.differentiableAt (by simp)).prodMk
    (hm.comp _ (h.2.2.1.differentiableAt (by simp)))
  have hf := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E n)).symm.differentiableAt.comp _ hr
  exact derivative_inj ((P.surface _ hv).lift_diff hd)
    (show DifferentiableAt ℝ (read T Ψ) (lift d Φ v) from hf) (P.undo T hv ht)

end Patch


end Corner.Tube

module
public import Resonant.Doublet.Energy

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}


def dot (F : ℝ → Strip.Field) (h : ℝ) (p : Plane) := deriv (fun s => F s p) h

lemma uniform_derivative (hf : Orbit.Uniform F) (h : ℝ) :
    Good (dot F h) ∧ HasDerivAt (fun t => mult (F t)) (mult (dot F h)) h := by
  let L := Complex.ofRealCLM.compLeftContinuousBounded Plane
  let A := Orbit.actL.restrictScalars ℝ
  let W := L (Orbit.swapMap (hf.step.bcf h) 1)
  have hw : ∀ p, W p = (dot F h p:ℂ) := fun _ => rfl
  have hg : Good (dot F h) :=
    (Lp.memLp (Orbit.bMap W)).ae_eq ((Orbit.bMap_ae W).trans (Eventually.of_forall hw))
  refine ⟨hg,?_⟩
  have he : (fun t => mult (F t)) = A ∘ L ∘ hf.bcf := by
    funext t
    exact congrArg multiply (Orbit.bMap_eq _ (F := F t) (fun _ => rfl)).symm
  have hj : mult (dot F h) = A W := congrArg multiply (Orbit.bMap_eq _ hw).symm
  rw [he,hj]
  exact (A.hasFDerivAt.comp h (L.hasFDerivAt.comp h (hf.hasDiff h))).hasDerivAt

lemma local_derivative (hf : OpTime.Local F r h) :
    Good (dot F h) ∧ HasDerivAt (fun t => mult (F t)) (mult (dot F h)) h := by
  obtain ⟨G,hg,he⟩ := hf.extend
  have he' : dot F h = dot G h :=
    funext fun p => Filter.EventuallyEq.deriv_eq (he.mono fun t ht => congrFun ht p)
  rw [he']
  obtain ⟨hp,hd⟩ := uniform_derivative hg.uniform h
  exact ⟨hp,hd.congr_of_eventuallyEq (he.mono fun _ h₁ => congrArg mult h₁)⟩

lemma applied (hf : OpTime.Local F r h) (Y : H) :
    HasDerivAt (fun t => mult (F t) Y) (mult (dot F h) Y) h :=
  (((ContinuousLinearMap.apply ℂ H Y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt h
    (local_derivative hf).2)

lemma entry_deriv (hf : OpTime.Local F r h) (u : graph S.A) (i j : Axis) :
    HasDerivAt (fun t => energy (entry S (F t) i j) u) (energy (entry S (dot F h) i j) u) h := by
  have he := (hasDerivAt_const h (slot S i u)).inner ℂ (applied hf (slot S j u))
  rw [inner_zero_left,add_zero] at he
  simp only [energy,entry_pair]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt h he


end Corner.FormSpeed

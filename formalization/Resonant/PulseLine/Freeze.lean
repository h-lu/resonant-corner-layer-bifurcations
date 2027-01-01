module
public import Resonant.PulseLine.Speed

@[expose] public noncomputable section
namespace Corner.PulseLine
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
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z X₁ : ℝ → X B} {G₁ : ℝ → Field N}

def Infinitesimal (d : Data N) (H : ℕ → ℝ) (p₀ : ℝ) (Ξ : ℕ → Controls → ScalarChart N) :=
  ∀ k l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop,
    ∀ t : ℝ, |t| ≤ (H i)^p₀ / (if l = 0 then 1 else 2) →
    ∀ r u, Box r → Box u →
      DifferentiableAt ℝ (fun a => iteratedDeriv l (Ξ i (Corner.move r u a)).b t) 0 ∧
      |deriv (fun a => iteratedDeriv l (Ξ i (Corner.move r u a)).b t) 0| ≤ C*(H i)^K ∧
      ∃ w, FieldVariation d d.closed
          (fun a y => iteratedDeriv l (fun s => (Ξ i (Corner.move r u a)).ψ s y) t) w ∧
        ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k w x‖ ≤ C*(H i)^K

lemma slices (ch : Charts B p A₀ Ξ γ T pwr) (hh : Down p.H) :
    ∀ᶠ i in atTop, ∀ r, Box r → ∀ t ∈ timeBox (p.H i) pwr,
      PulseChart.AtTime B p A₀ Ξ i r T t := by
  filter_upwards [indexed_iff.mp (ch.paths hh).slices] with i hi r hr t ht
  have he := (hi (⟨r,hr⟩,⟨r,hr⟩)).self_of_nhds _ ht
  simpa only [Function.uncurry_def,pulsePath,alongControl,move_zero] using! he

theorem freeze (q₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
    (hr : ρ < B.d.r₀) (ch : Charts B p A₀ Ξ γ T pwr)
    (hi : Infinitesimal B.d p.H pwr Ξ) :
    Freeze v p B.d D U A₀ γ pwr Ξ := by
  obtain ⟨he,hf,_⟩ := q₀.errors B.ok q₀.label hr
  refine ⟨he,hf,⟨1,one_pos,?_⟩,hi⟩
  filter_upwards [square q₀ ch,slices ch q₀.built.1] with i hs ht
  have hp := q₀.built.1.1 i
  refine ⟨by rw [one_mul]; exact hs,fun r hu => ?_⟩
  have h₀ := ht r hu 0 (abs_le.mp (abs_zero.le.trans (Real.rpow_nonneg hp.le _)))
  obtain ⟨h₁,_,h₂,h₃⟩ := identify q₀ hu h₀
  obtain ⟨_,hφ⟩ := (q₀.data i hu).1
  refine ⟨h₂,h₃,⟨J i,(q₀.picked i).1,
    (count q₀.past r (center_mem hp)).mpr hφ.count⟩,?_,?_⟩
  · rintro b ⟨ψ,hψ⟩ hn
    obtain ⟨j,rfl⟩ := hφ.reg.occurs ⟨ψ,(mode q₀.past r (center_mem hp)).mp hψ⟩
    have hj : j ≠ J i := fun h => hn (h.symm ▸ h₁.symm)
    linarith only [hφ.gap j hj,Real.rpow_pos_of_pos hp p.L]
  · intro t hs'
    have hx := ht r hu t (abs_le.mp hs')
    refine ⟨hx.frame,fun l hl hn => ?_⟩
    linarith only [abs_sub_abs_le_abs_sub l ((Ξ i r).b t),hx.center,hx.gap _ hl hn,
      Real.rpow_pos_of_pos hp p.L]


end Corner.PulseLine

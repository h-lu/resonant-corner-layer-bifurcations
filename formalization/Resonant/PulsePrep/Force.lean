module
public import Resonant.PulsePrep.Rate

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}
variable {Φ Ψ₀ : Controls → Field N} {Z₁ : ℝ → Field N} {R₀ S₀ : Controls → ℝ}

lemma box_germ (hf : SquareBound R₀ a)
    (he : ∀ r u, Box r → Box u →
      (fun t => S₀ (move r u t)) =ᶠ[𝓝 (0:ℝ)] fun t => R₀ (move r u t)) :
    SquareBound S₀ a := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  refine ⟨?_,fun u hu => ?_⟩
  · rw [show S₀ r = R₀ r from by simpa only [move_zero] using (he r r hr hr).eq_of_nhds]
    exact h₁
  obtain ⟨hd,hb⟩ := h₂ u hu
  exact ⟨hd.congr_of_eventuallyEq (he r u hr hu), (he r u hr hu).deriv_eq ▸ hb⟩

lemma three_terms {P₁ : Field N} (hd : Geometry d) (hψ : ContinuousOn ψ d.closed)
    (hu : ContinuousOn u d.closed) (hf : ContinuousOn f d.closed) (hg : ContinuousOn g d.closed)
    (he : EqOn P₁ (fun x => u x + (a*f x + b*g x)) d.closed) :
    Pairing d ψ P₁ = Pairing d ψ u + (a*Pairing d ψ f + b*Pairing d ψ g) := by
  have h₁ : IntegrableOn (fun x => a*(ψ x*f x)) d.Ω :=
    Counting.int hd (continuousOn_const.mul (hψ.mul hf))
  have h₂ : IntegrableOn (fun x => b*(ψ x*g x)) d.Ω :=
    Counting.int hd (continuousOn_const.mul (hψ.mul hg))
  have h₃ : IntegrableOn (fun x => ψ x*u x) d.Ω := Counting.int hd (hψ.mul hu)
  have h₄ : IntegrableOn (fun x => a*(ψ x*f x) + b*(ψ x*g x)) d.Ω := h₁.add h₂
  unfold Pairing
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂,← integral_add h₃ h₄]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro x hx
  dsimp only
  rw [he (subset_closure hx)]
  ring

def projected (p : Pulses N) (d : Data N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  Pairing d ((Ξ i r).ψ 0) (residual (p.dataAt d r) (adjusted p d A₀ i r) (p.H i))

def test (p : Pulses N) (d : Data N) (Ξ : ℕ → Controls → ScalarChart N)
    (Ψ : ℕ → Field N) (i : ℕ) (r : Controls) :=
  Pairing d ((Ξ i r).ψ 0) (fast (p.H i) (Ψ i))

theorem Stage.project (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hd : Geometry d) (hf : Freeze v p d D U A₀ γ p₀ Ξ) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      let w := move r u t
      projected p d A₀ Ξ i w / p.S i =
        Pairing d ((Ξ i w).ψ 0) (err p d A₀ i 0 (p.H i) w) / p.S i +
        (test p d Ξ p.e i w * (w i).1 +
          (p.H i)^(-p.D₀)*test p d Ξ p.f i w * (w i).2) := by
  obtain ⟨_,_,hg⟩ := q.err_jet hd 0 0
  filter_upwards [normalized hd q.built.1 hf,hg] with i hi he r u hr hu
  obtain ⟨_,hw,_⟩ := (hi r hr).2.2 u hu
  obtain ⟨_,ht,_⟩ := ((he _ (middle q.built.1 i)) r hr).2.2 u hu
  filter_upwards [hw.2.2.1,ht.2.2.1] with t hw ht
  have hc {f : Field N} (hs : Smooth d.closed f) : ContinuousOn (fast (p.H i) f) d.closed :=
    continuousOn_const.mul (Physical.lap_cont (fun _ hx => (hs _ hx).of_le (by simp)))
  obtain ⟨h₁,h₂⟩ := q.smooth i
  have hp := positive_S q.built.1 i
  have h := three_terms hd (cont hw) (cont ht) (hc h₁) (hc h₂) (q.center_split hr hu i t)
  dsimp only [projected,test]
  rw [h,Pulses.nu]
  field_simp


end Corner.PulsePrep

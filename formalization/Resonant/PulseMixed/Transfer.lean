module
public import Resonant.PulseMixed.Envelope

@[expose] public noncomputable section
namespace Corner.PulseMixed
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


open FirstTrace
lemma swap_variation (hd : Geometry d) (h₀ : FieldVariation d d.closed F f)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), EqOn (G t) (F t) d.closed ∧ Smooth d.closed (G t)) :
    FieldVariation d d.closed G f := by
  refine ⟨h₀.1,first_congr h₀.2.1 (he.mono fun _ h => h.1),he.mono fun _ h => h.2,
    fun k => first_congr (h₀.2.2.2.1 k) ?_,fun h => (strict_closure hd h).elim⟩
  filter_upwards [he,h₀.2.2.1] with t ht hs
  exact on_closure (closed hd) ht.2 hs ht.1 k

lemma square_swap {Q : Controls → Field N} (hd : Geometry d) (hp : SquareJet d P k a)
    (he : ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      EqOn (Q (move r u t)) (P (move r u t)) d.closed ∧ Smooth d.closed (Q (move r u t))) :
    SquareJet d Q k a := by
  intro r hr
  have h₁ := (he r r hr hr).self_of_nhds
  rw [move_zero] at h₁
  have hf := hp r hr
  refine ⟨h₁.2,fun x hx => ?_,fun u hu => ?_⟩
  · rw [on_closure (closed hd) h₁.2 hf.1 h₁.1 k hx]
    exact hf.2.1 x hx
  obtain ⟨f,hs,hb⟩ := hf.2.2 u hu
  exact ⟨_,swap_variation hd hs (he r u hr hu),hb⟩

lemma Envelope.swap (hd : Geometry d) (h₀ : Envelope d H k G₀)
    (he : ∀ᶠ i in atTop, ∀ h ∈ grid H i, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      EqOn (G₁ i h (move r u t)) (G₀ i h (move r u t)) d.closed ∧
        Smooth d.closed (G₁ i h (move r u t))) :
    Envelope d H k G₁ := by
  obtain ⟨a,ha,b,hb⟩ := h₀
  refine ⟨a,ha,b,?_⟩
  filter_upwards [hb,he] with i hi he h ht
  exact square_swap hd (hi h ht) (he h ht)

lemma along_square {P : Data N → Field N} (hd : Geometry d) (ht : Terms p)
    (he : ∀ r, Box r → ∀ x ∈ d.closed, AlongField (p.dataAt d r) (directions p d) d.closed
      P (fun f => ‖iteratedFDeriv ℝ k f x‖) a) :
    SquareJet d (fun r => P (p.dataAt d r)) k a := by
  obtain ⟨x,hx⟩ := hd.2.2.2.2.1
  intro r hr
  have hf := he r hr x hx.1
  refine ⟨hf.1,fun z hz => (he _ hr _ hz).2.1,fun u hu => ?_⟩
  obtain ⟨f,hv,_⟩ := hf.2.2 _ ⟨u,hu,rfl⟩
  refine ⟨f,?_,fun z hz => ?_⟩
  · simp only [ht.line d hr hu]
    exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,fun h => (strict_closure hd h).elim⟩
  obtain ⟨g,hg,hb⟩ := (he r hr z hz).2.2 _ ⟨u,hu,rfl⟩
  have hfg : EqOn f g d.closed := fun y hy => (hv.2.1.1 y hy).unique (hg.2.1.1 y hy)
  rw [on_closure (closed hd) hv.1 hg.1 hfg k hz]
  exact hb


end Corner.PulseMixed

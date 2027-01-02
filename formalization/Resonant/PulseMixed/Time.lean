module
public import Resonant.PulseMixed.Curve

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


lemma clock_step {f : Line} (ht : t ∈ span) (hh : 0 < h) (hb : h ≤ Real.log 2)
    (hs : ∀ t ∈ span, ContDiffAt ℝ ∞ f t)
    (hm : ∀ t ∈ span, ‖iteratedDeriv (l+2) f t‖ ≤ c)
    (hf : ∀ t ∈ span, ‖iteratedDeriv l f t‖ ≤ a)
    (he : 2*a + (1+c)*h*h ≤ h*b) :
    ‖iteratedDeriv (l+1) f t‖ ≤ b := by
  have hd (m : ℕ) : ∀ t ∈ span, ContDiffAt ℝ ∞ (iteratedDeriv m f) t := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hs
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact fun _ ht => (ih _ ht).derivWithin (by simp)
  have hc := hd l
  simp only [iteratedDeriv_succ] at hm ⊢
  exact (mul_le_mul_iff_right₀ hh).mp ((difference ht hh hb hc hm hf).trans he)

variable {L₁ : ℕ → ℕ → ℝ → Controls → Field N}

lemma advance (hh : Down H) (ht : Tracks d H L₁) (hp : Envelope d H 0 (L₁ (l+2)))
    (hr : RapidOn d H (L₁ l)) : RapidOn d H (L₁ (l+1)) := by
  intro K
  obtain ⟨C,hC,hb⟩ := hp.standard hh
  obtain ⟨P,hP⟩ := TimeJet.margins (centers hh) 0 K C hC length
  filter_upwards [ht,hb,hP,hr (P+K+1)] with i hi hc hs he h hm x hx
  obtain ⟨t,ht,rfl⟩ := backward hh hm
  have hv : H i ^ P ≤ Real.log 2 := by
    simpa only [centers,sub_zero,Real.rpow_zero,mul_one] using hs.1
  have ha := Real.rpow_pos_of_pos (hh.1 i) P
  intro r h₀
  have both (u : Controls) (h₁ : Box u) :
      ‖L₁ (l+1) i (timeH (H i) t) r x‖ ≤ H i ^ K ∧
      ∃ v, HasDerivAt (fun a => L₁ (l+1) i (timeH (H i) t) (move r u a) x) v 0 ∧
        ‖v‖ ≤ H i ^ K := by
    obtain ⟨f,g,hg⟩ := hi x hx _ _ h₀ h₁
    have hb (k : ℕ) (a : ℝ)
        (h : ∀ s ∈ grid H i, Bound (fun r => L₁ k i s r x) a) :
        ∀ t ∈ span, ‖iteratedDeriv k f t‖ ≤ a ∧ ‖iteratedDeriv k g t‖ ≤ a := by
      intro s hs
      have hu := h _ (forward hh i hs) _ h₀
      obtain ⟨v,hv,he⟩ := hu.2 u h₁
      have hd := (hg _ hs).2.2 k
      rw [← hd.1,hd.2.unique hv]
      exact ⟨hu.1,he⟩
    have h₂ := hb (l+2) _ fun s h => from_jet (hc _ h) hx
    have h₃ := hb l _ fun s h => he _ h _ hx
    have hd := (hg _ ht).2.2 (l+1)
    rw [hd.1]
    exact ⟨clock_step ht ha hv (fun s h => (hg _ h).1) (fun _ h => (h₂ _ h).1)
      (fun _ h => (h₃ _ h).1) hs.2,_,hd.2,
      clock_step ht ha hv (fun s h => (hg _ h).2.1) (fun _ h => (h₂ _ h).2)
        (fun _ h => (h₃ _ h).2) hs.2⟩
  exact ⟨(both r h₀).1,fun u h => (both u h).2⟩

include q₀ c₀ in
theorem temporal (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ)
    (hr : ρ < B.d.r₀) (l : ℕ) : RapidOn B.d p.H (levels p B.d A₀ R₁ D l) := by
  induction l with
  | zero => exact initial q₀ c₀ hv hu hγ hr
  | succ l ih => exact advance q₀.built.1 (traces q₀ c₀) (polynomial q₀ c₀ hv hr (l+2) 0) ih


end Corner.PulseMixed

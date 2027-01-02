module
public import Resonant.PulseMixed.Standard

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


lemma step {f : Line} (ht : t ∈ Icc (-b) b) (hu : a ∈ Icc (-b) b)
    (hs : ∀ t ∈ Icc (-b) b, ContDiffAt ℝ ∞ f t)
    (hm : ∀ t ∈ Icc (-b) b, ‖deriv (deriv f) t‖ ≤ c) :
    ‖f a - f t - (a-t) * deriv f t‖ ≤ c*|a-t| * |a-t| := by
  have ha : t ∈ uIcc t a := left_mem_uIcc
  have hb : a ∈ uIcc t a := right_mem_uIcc
  have hi : uIcc t a ⊆ Icc (-b) b :=
    Icc_subset_Icc (le_min ht.1 hu.1) (max_le ht.2 hu.2)
  have hpos := (norm_nonneg _).trans (hm t ht)
  let g := fun u : ℝ => f u - u * deriv f t
  have hg (u) (hu : u ∈ uIcc t a) : HasDerivAt g (deriv f u - deriv f t) u := by
    have hh := ((hs u (hi hu)).differentiableAt (by simp)).hasDerivAt.sub
      ((hasDerivAt_id' u).mul_const (deriv f t))
    rw [one_mul] at hh
    exact hh
  have hd (u) (hu : u ∈ uIcc t a) : ‖deriv g u‖ ≤ c*|a-t| := by
    rw [(hg u hu).deriv]
    refine ((convex_Icc (min t a) (max t a)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => ((hs v (hi hv)).derivWithin (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).differentiableAt
        (by simp)) (fun v hv => hm v (hi hv)) ha hu).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) hpos
  have hh := (convex_Icc (min t a) (max t a)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hg u hu).differentiableAt) hd ha hb
  rw [Real.norm_eq_abs (a-t)] at hh
  rw [show f a - f t - (a-t)*deriv f t = g a - g t by unfold g; ring]
  exact hh

lemma difference {f : Line} (ht : t ∈ Icc (-b) b) (hh : 0 < h) (hb : h ≤ b)
    (hs : ∀ t ∈ Icc (-b) b, ContDiffAt ℝ ∞ f t)
    (hm : ∀ t ∈ Icc (-b) b, ‖deriv (deriv f) t‖ ≤ c)
    (hf : ∀ t ∈ Icc (-b) b, ‖f t‖ ≤ a) :
    h*‖deriv f t‖ ≤ 2*a + (1+c)*h*h := by
  obtain ⟨u,hu,he⟩ : ∃ u ∈ Icc (-b) b, |u-t| = h := by
    rcases le_total t 0 with hl|hl
    · exact ⟨t+h,⟨by linarith [ht.1],by linarith⟩,by rw [add_sub_cancel_left,abs_of_pos hh]⟩
    · exact ⟨t-h,⟨by linarith,by linarith [ht.2]⟩,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hh]⟩
  have h₁ := step ht hu hs hm
  rw [he] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub ((u-t)*deriv f t) (f u-f t) 0
  rw [sub_zero,sub_zero,norm_sub_rev,norm_mul,Real.norm_eq_abs (u-t),he] at h₂
  linarith only [h₁,h₂,hf u hu,hf t ht,norm_sub_le (f u) (f t),sq_nonneg h]


end Corner.PulseMixed

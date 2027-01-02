module
public import Resonant.ShapeDefect.Recursion

@[expose] public noncomputable section
namespace Corner.ShapeDefect
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (radial_curvature radial_linear radial_second curvature linear second)
variable {l : ℕ}

structure Profiles (v : Normal) (P : Revolution) (S : ℕ → Profile) : Prop where
  data : ∀ i : ℕ, Growing P.I (1+(i:ℤ)) (S i)
  zero : S 0 = lead v P
  exact_jet : ∀ ρ ∈ P.I, ∀ j x s,
    iteratedDeriv j (formalDefect P ρ (base P ρ) (inverse P ρ) (shaped S) j x s) 0 = 0

theorem profiles (hv : Calibrated v) (hf : TorusFamily P) : ∃ S, Profiles v P S := by
  obtain ⟨S,hs,he⟩ := build hv hf
  have h₀ : S 0 = lead v P := he 0
  have hpre (j : ℕ) : Prefix P.I j S := fun _ _ => hs _
  refine ⟨S,hs,h₀,fun ρ hr j x s => ?_⟩
  rw [(agree hf (hpre (j+1)) hr x s).iteratedDeriv_eq]
  have hp : (ρ,x) ∈ Sector P.I := ⟨hr,trivial⟩
  cases j with
  | zero => exact zeroth hv hf h₀ hp s
  | succ j => exact successor hf (hpre (j+1)) h₀ (he (j+1)) hp s

lemma Profiles.lead_term (hs : Profiles v P S) (ρ x s : ℝ) :
    shaped S 0 ρ s x = v.lower (s / (base P ρ).a x) / ((base P ρ).a x)^2 := by
  rw [shaped,hs.zero]
  exact leading_value v P ρ s x

lemma Profiles.regular (hs : Profiles v P S) (j : ℕ) (hr : ρ ∈ P.I) (s : ℝ) :
    Function.Periodic (shaped S j ρ s) period ∧ ∀ x, ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ × ℝ => shaped S j p.1 p.2.1 p.2.2) (ρ,s,x) :=
  ⟨((hs.data j).smooth_at s ρ hr).1,fun x => (hs.data j).reorder hr x s⟩

lemma Profiles.estimate (hs : Profiles v P S) (hf : TorusFamily P) (hk : K ⊆ P.I)
    (hc : IsCompact K) (j k : ℕ) : ∃ C > 0, ∀ ρ ∈ K, ∀ s x,
    ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ × ℝ => shaped S j p.1 p.2.1 p.2.2) (ρ,s,x)‖ ≤
      C*(1+|s|)^(j+1) := by
  have h : Growing P.I ((j+1:ℕ):ℤ) (S j) := by
    rw [Nat.cast_succ,add_comm]
    exact hs.data _
  exact h.estimate hf.1 hk hc k

end Corner.ShapeDefect

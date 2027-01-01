module
public import Resonant.ShapeCut.Choice

@[expose] public noncomputable section
namespace Corner.ShapeCut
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
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}

def sumTerm (P : Revolution) (S : ℕ → Profile) (θ : Line) (α : ℕ → ℝ)
    (j : ℕ) (ρ h z x : ℝ) :=
  scaledTerm (base P) (shaped S) θ α j ρ h z x

structure Chosen (P : Revolution) (K : Set ℝ) (S : ℕ → Profile) (θ : Line)
    (α : ℕ → ℝ) : Prop where
  cut : Cut θ 1
  down : Down α
  anti : StrictAnti α
  small : ∀ j, Small K θ j (rad P (S (j+1))) (α j)

theorem choose (hs : Profiles v P S) (hf : TorusFamily P) (hk : K ⊆ P.I)
    (hc : IsCompact K) : ∃ θ α, Chosen P K S θ α := by
  obtain ⟨θ,ht⟩ := RefBuild.cut_exists one_pos
  have hh (j : ℕ) : Growing P.I (j+2:ℕ) (rad P (S (j+1))) :=
    (growth hf (hs.data (j+1))).mono (by omega)
  obtain ⟨α,hd,ha,hb⟩ := choose_width
    (D := fun j => Small K θ j (rad P (S (j+1)))) (fun j => shrink (hh j) hf.1 hk hc ht)
  exact ⟨θ,α,ht,hd,ha,hb⟩

lemma Chosen.estimate (h₀ : Chosen P K S θ α) (hr : ρ ∈ K) (hh : 0 < h)
    (hz : |z| ≤ 2*Rlog h) (x : ℝ) (j k : ℕ) (hk : k ≤ j+1) :
    ‖iteratedFDeriv ℝ k (fun p : Box =>
      sumTerm P S θ α j (ρ*Real.exp p.1) (h*Real.exp p.2.1)
        p.2.2.1 p.2.2.2) (0,0,z,x)‖ ≤
          (1/2:ℝ)^(j+1)*h^(((j:ℝ)+1)/2) :=
  h₀.small j ρ hr h hh z hz x k hk

end Corner.ShapeCut

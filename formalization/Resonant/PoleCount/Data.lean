module
public import Resonant.PoleCount.Neighbors

@[expose] public noncomputable section
namespace Corner.PoleCount
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}

def mix (σ : Bool) (b c : ℝ) := if σ then b+c else b-c

def number (G : Block v P) (σ : Bool) (x h : ℝ) (n m : ℕ) :=
  mix σ (ModeProduct.coeffB v (G.Y x) (ShapeFrame.waves G x) h n m)
    (ModeProduct.coeffC v (G.Y x) (ShapeFrame.waves G x) h n m)

structure Point (G : Block v P) (K : Set ℝ) (ε : ℝ) (x h : ℝ) (n m : ℕ) : Prop where
  mem : x ∈ K
  small : h ∈ Ioo 0 ε
  center : CenterAt (G.levels x) h n m
  allowed : Quartic.Allowed v (G.Y x) h m
  rapid : rapidWave (ShapeFrame.waves G x h n m)

def bad (G : Block v P) (K : Set ℝ) (ε : ℝ) (σ : Bool) (m n : ℕ) :=
  {x | ∃ h, Point G K ε x h n m ∧ |number G σ x h n m| < h^8}

structure Local (G : Block v P) (K : Set ℝ) (ε C : ℝ) (j : ℕ) : Prop where
  interval : ShapeInterval P.I K
  inside : K ⊆ interior G.K
  pos : 0 < ε
  bound : 0 < C
  roots : ∀ n m, j ≤ n+m → 0 < n → ∃ H,
    ShapeGraph.Graph v.a K ε C 1 n m (ShapeGraph.mean G.levels n m) H

lemma local_data (hi : ShapeInterval P.I K) (hk : K ⊆ interior G.K) :
    ∃ ε C j, Local G K ε C j := by
  obtain ⟨ε,hε,C,hC,he⟩ := ShapeExpansion.centers hi hk
  obtain ⟨j,hj⟩ := he 1 one_pos
  refine ⟨ε,C,j,hi,hk,hε,hC,fun n m hn hp => ?_⟩
  obtain ⟨H,hH,_⟩ := (hj n m hn).2 hp
  exact ⟨H,hH⟩

structure Double (G : Block v P) (K : Set ℝ) (x : ℝ) (R : Regime ι) (N D : ι → ℕ)
    (s : ℝ) (σ : Bool) (Y T : ι → ℝ) : Prop where
  mem : x ∈ K
  split : SeparateDegrees v (G.Y x)
  pole : s = 1/4 ∨ s = 3/4
  along : ModeGap.Along R (G.levels x) N D
  track : ModeGap.Track R v (G.Y x) N D s
  wide : ∀ᶠ i in R.l, ∀ τ, PoleGap.Wide v (G.Y x) (R.h i) (PoleGap.degree τ (D i))
  dist : ∃ A > 0, ∀ᶠ i in R.l, (R.h i)^8 ≤ A*|Y i-x| ∧ |Y i-x| ≤ A*(R.h i)^5
  graph : ∃ ε C j, Local G K ε C j ∧ ∀ᶠ i in R.l,
    j ≤ N i + D i ∧ Point G K ε x (R.h i) (N i) (D i) ∧
    Point G K ε (Y i) (T i) (N i) (D i)
  first : ∀ᶠ i in R.l, |number G σ x (R.h i) (N i) (D i)| < (R.h i)^8
  second : ∀ᶠ i in R.l, |number G σ (Y i) (T i) (N i) (D i)| < (T i)^8

end Corner.PoleCount

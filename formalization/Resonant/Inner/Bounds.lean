module
public import Resonant.Inner.Converse
public import Resonant.Prescription.Sequence

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

def Includes (d : Data N) (D : Set (E N)) (U : Family N) (b : ℝ) (M : ℕ) (h a : ℝ) :=
  ∀ g, Solves d h g → SupLE d (g-U h) a → Layer d D b M 0 h g

def Constrains (d : Data N) (D : Set (E N)) (U : Family N) (b : ℝ) (M : ℕ) (h a : ℝ) :=
  ∀ g, Layer d D b M 0 h g → SupLE d (g-U h) a

lemma include_if (hd : Geometry d) (hc : Captures d U χ H t a)
    (he : ExactSlice d D b M 0 (timeH H t) (fun x => x^2 = -χ.m t) (χ.u t)) :
    Includes d D U b M (timeH H t) a := by
  intro g hg hs
  obtain ⟨y,hy,hy'⟩ := hc g hg hs
  obtain ⟨hl,⟨_,hb⟩,h₁,h₂⟩ := he.1 _ hy
  refine ⟨hl,⟨hg,bounds_same hd (EqOn.symm hy') hb⟩,fun z hz => ?_,fun z hz => ?_⟩
  · exact (hy' (hl.1 hz).1).trans_lt (h₁ _ hz)
  exact (h₂ _ hz).trans_eq (hy' hz.1.1).symm

lemma constrain_if (hc : AllSmall d U χ H t a)
    (he : ExactSlice d D b M 0 (timeH H t) (fun x => x^2 = -χ.m t) (χ.u t)) :
    Constrains d D U b M (timeH H t) (timeH H t*a) := by
  intro g hg x hx
  obtain ⟨y,⟨hy,hy'⟩,_⟩ := he.2 g hg
  rw [Pi.sub_apply,hy' hx]
  exact hc y hy x hx

lemma short_all {H₀ : ℕ → ℝ} (hh : Down H₀) {Q : ℕ → ι → ℝ → Prop}
    (hq : ∀ᶠ z in (narrow (indexed hh ι)).l, Q z.1.1 z.1.2 z.2) :
    ∀ᶠ z in short H₀, ∀ i, Q z.1 i z.2 := by
  apply short_iff.mpr
  filter_upwards [narrow_iff.mp hq] with P hP
  filter_upwards [indexed_iff.mp (boxes_iff.mp hP)] with k hk t ht i
  exact hk i t ht

lemma short_power {H₀ : ℕ → ℝ} (hh : Down H₀) (P : ℝ) :
    ∀ᶠ z in short H₀, |z.2| ≤ H₀ z.1^P := short_time hh P

end Corner.Inner

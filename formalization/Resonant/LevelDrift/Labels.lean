module
public import Resonant.LevelDrift.Short

@[expose] public noncomputable section
namespace Corner.LevelDrift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

variable {H T U E : ℝ}

open Away
variable {ι : Type} {R : Regime ι} {τ₁ μ₁ : ι → ℝ} {n₁ m₁ : ι → ℕ} {σ₁ : ι → Bool}
  {F : Line}
variable {j₁ d₁ : ι → ℕ}
open RankOne (across range_fst over_iff)
open Isolate (move)

def candidates (R : Regime ι) (τ₁ : ι → ℝ) (M : Cylinder) (L : Levels) (i : ι) :=
  {p : ℕ × ℕ × Bool | admissible M p.2.1 ∧
    |L (timeH (R.h i) (τ₁ i)) p.1 p.2.1 p.2.2| ≤ 2*R.h i^9}

lemma identify (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : MeanWindow.Separate v M) (ht : Short R τ₁)
    (hc : ∀ᶠ i in R.l, MeanWindow.Center M L (R.h i) (n₁ i) (m₁ i)) :
    ∀ᶠ i in R.l, ∀ p ∈ candidates R τ₁ M L i, p.1 = n₁ i ∧ p.2.1 = m₁ i := by
  let Q := across R (candidates R τ₁ M L)
  have he : Tendsto Prod.fst Q.l R.l := range_fst _ _
  have hj : ∀ᶠ z in Q.l, z.2 ∈ candidates R τ₁ M L z.1 :=
    over_iff.mpr (Eventually.of_forall fun _ _ h => h)
  exact over_iff.mp (label (R := Q) (τ₁ := fun z => τ₁ z.1) (n₁ := fun z => n₁ z.1)
    (m₁ := fun z => m₁ z.1) (j₁ := fun z => z.2.1) (d₁ := fun z => z.2.2.1)
    (σ₁ := fun z => z.2.2.2) hv hm hw hs (he.eventually ht) (he.eventually hc)
    (hj.mono fun _ h => h.1) (hj.mono fun _ h => h.2))

lemma moved (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : MeanWindow.Separate v M) (ht : Short R τ₁)
    (hc : ∀ᶠ i in R.l, MeanWindow.Center M L (R.h i) (n₁ i) (m₁ i)) :
    ∀ᶠ i in R.l, ∀ a u, MMode v (CenterRank.single M) (timeH (R.h i) (τ₁ i)) a u →
      |a| ≤ 2*R.h i^9 → ∃ σ, a = L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) σ := by
  let Q := Isolate.move ht.small
  filter_upwards [identify hv hm hw hs ht hc,
    Q.down.eventually (Azimuth.exact_levels hv hm hw.1),
    FieldEnergy.systems (𝓜 := CenterRank.single M) hv (fun _ => hm) Q]
    with i hj he hP a u hu ha
  obtain ⟨P⟩ := hP
  obtain ⟨j,d,_,hd,f,hf⟩ := PacketSpace.hit P hu
  obtain ⟨n,σ,rfl⟩ := he.covers _ _ _ hf
  obtain ⟨h₁,h₂⟩ := hj (n,d.natAbs,σ) ⟨hd,ha⟩
  change n = n₁ i at h₁
  change d.natAbs = m₁ i at h₂
  exact ⟨σ,by rw [h₁,h₂]; rfl⟩

end Corner.LevelDrift

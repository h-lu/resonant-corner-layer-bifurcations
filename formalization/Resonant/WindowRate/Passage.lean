module
public import Resonant.WindowSum.Fits
public import Resonant.Quartic.Values

@[expose] public noncomputable section
namespace Corner.WindowRate
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}

structure Passage (v : Normal) (Y : Cylinder) (L : Levels) (ψ : Traveling)
    (d : Data N) (U : Family N) (f : Field N) (A : ℝ) (M : ℕ) (θ p T C₀ : ℝ) : Prop where
  geom : Geometry d
  ref : Reference v d d.surface U
  smooth : ModelSmooth Y
  calibration : Calibrated v
  waves : Waves v Y L ψ
  centers : CentersLaw v Y L
  separate : Separate v Y
  exponent : 10 ≤ p
  windows : ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ n m : ℕ, 0 < n → High H n → meanLevel L H n m = 0 →
      if Y.toroidal then 0 < m → ∃ B C,
        Coefficients v Y H m (ψ H n m) B C ∧ 0 < B ∧ B+C ≠ 0 ∧ B-C ≠ 0 ∧
          EndWindow d U f true 4 A M θ H p T C₀ B C
      else m = 0 → EndWindow d U f false 2 A M θ H p T C₀ 0 0

theorem reduce (hv : Calibrated v) (hd : Geometry d) (hr : Reference v d d.surface U)
    (hm : ModelSmooth Y) (hw : Waves v Y L ψ) (hl : CentersLaw v Y L)
    (hs : Separate v Y) (he : EndLaw v d U f Y L ψ)
    (h : ∀ A M θ p T C₀, Passage v Y L ψ d U f A M θ p T C₀ →
      ∀ _S : Scheme v Y L p, many d A M θ c) : LowerBound d c := by
  obtain ⟨R,hR,h₀⟩ := he
  refine ⟨R,hR,fun M θ ho ht => ?_⟩
  filter_upwards [h₀ M θ ho ht] with A ha
  obtain ⟨p,hp,T,_,C₀,_,hw'⟩ := ((eventually_ge_atTop (10:ℝ)).and ha).exists
  obtain ⟨S⟩ := arrange hv hm hw hl hs hp
  exact h _ _ _ _ _ _ ⟨hd,hr,hm,hv,hw,hl,hs,hp,hw'⟩ S

namespace Passage
variable (F : Passage v Y L ψ d U f A M θ p T C₀)
include F

lemma regular :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ t ∈ timeBox H p, smoothAt d U (timeH H t) := by
  have he : ∀ᶠ h in 𝓝[>] (0:ℝ), smoothAt d U h := F.ref.1.mono fun _ h => h.2
  exact (across F.exponent he).mono fun _ h t ht => h _ ⟨t,ht,rfl⟩

lemma linear (hy : Y.toroidal = false) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ n, 0 < n → High H n → meanLevel L H n 0 = 0 →
      1 ≤ (localSet d A M θ H p).encard := by
  filter_upwards [eventually_mem_nhdsWithin,F.windows] with H hH he n hn hh hz
  have hw := he n 0 hn hh hz
  simp [hy] at hw
  exact SingularPatch.one hH (by rfl) hw

end Passage

end Corner.WindowRate

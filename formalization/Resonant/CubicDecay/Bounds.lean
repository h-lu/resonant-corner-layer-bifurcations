module
public import Resonant.Carrier.Replacement
public import Resonant.SupWave.Expansion

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

def Bounded (R : Regime ι) (F : ι → Wave) :=
  ∃ C > 0, ∀ᶠ i in R.l, rapidWave (F i) ∧ waveNorm (F i) ≤ C ∧ ∀ z x, ‖F i z x‖ ≤ C

def Slow (R : Regime ι) (F : ι → Wave) :=
  ∀ n : ℕ, Bounded R (fun i => dx^[n] (F i))

lemma Bounded.congr (hf : Bounded R F) (he : ∀ᶠ i in R.l, G i = F i) : Bounded R G := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,(he.and h).mono fun i hi => hi.1.symm ▸ hi.2⟩

lemma Bounded.add (hf : Bounded R F) (hg : Bounded R G) : Bounded R (fun i => F i + G i) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,g⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,g] with i hi hj
  exact ⟨add_rapid hi.1 hj.1,(Trial.wave_add hi.1 hj.1).trans (add_le_add hi.2.1 hj.2.1),
    fun z x => (norm_add_le ..).trans (add_le_add (hi.2.2 z x) (hj.2.2 z x))⟩

lemma Bounded.mul (hf : Bounded R F) (hg : Bounded R G) : Bounded R (fun i => F i * G i) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,g⟩ := hg
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [h,g] with i hi hj
  exact ⟨mul_rapid hi.1 hj.1,(Carrier.product_norm hi.1 hj.1 hi.2.2).trans
    (mul_le_mul_of_nonneg_left hj.2.1 hC.le),fun z x => (norm_mul_le ..).trans
    (mul_le_mul (hi.2.2 z x) (hj.2.2 z x) (norm_nonneg _) hC.le)⟩

lemma Bounded.scaled (hf : Bounded R F) (ha : ∀ᶠ i in R.l, ‖X i‖ ≤ 1) :
    Bounded R (fun i => X i • F i) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ha] with i hi hx
  refine ⟨smul_rapid hi.1 _,?_,fun z x => ?_⟩
  · rw [Trial.wave_smul hi.1]
    exact (mul_le_of_le_one_left (Quartic.wave_nonneg _) hx).trans hi.2.1
  rw [Pi.smul_apply,Pi.smul_apply,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hi.2.2 z x)

lemma wave_star (f : Wave) : waveNorm (star f) = waveNorm f := by
  rw [waveNorm,Packets.bracket_star,Complex.conj_re,waveNorm]

lemma Bounded.conjugate (hf : Bounded R F) : Bounded R (fun i => star (F i)) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi
  exact ⟨star_rapid hi.1,(wave_star _).le.trans hi.2.1,
    fun z x => by simpa only [Pi.star_apply,norm_star] using hi.2.2 z x⟩

lemma Slow.step (hf : Slow R F) : Slow R (fun i => dx (F i)) := by
  intro n
  simpa only [Function.iterate_succ_apply] using hf (n+1)

lemma Slow.base (hf : Slow R F) : Bounded R F := hf 0

lemma Slow.rapid (hf : Slow R F) : ∀ᶠ i in R.l, rapidWave (F i) := by
  obtain ⟨_,_,h⟩ := hf.base
  exact h.mono fun _ hi => hi.1

end Corner.CubicDecay

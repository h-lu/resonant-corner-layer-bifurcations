module
public import Resonant.Prescription.Diagram

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


lemma widen_estimates (hh : 0 < H) (h₃ : 0 < χ.M₃ d 0)
    (hw : RootEstimates d H t L b χ) (hb : b ≤ ε) :
    RootEstimates d H t L ε χ := by
  refine ⟨fun x hx => ?_,fun hn => ?_⟩
  · obtain ⟨h₁,h₂,h₃⟩ := hw.1 x hx
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)),h₃⟩
  obtain ⟨h₁,h₂⟩ := hw.2 hn
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hb (div_nonneg
    (mul_nonneg (mul_pos hh (Real.exp_pos _)).le (Real.sqrt_nonneg _)) h₃.le)),h₂⟩

lemma curvature_bound (hx : |x + z| ≤ b) (hy : |y + z| ≤ b) (ha : |y + 2*a^2| ≤ b) :
    |x + 2*a^2| ≤ 3*b := by
  rw [abs_le] at hx hy ha ⊢
  constructor <;> linarith

lemma scale_of_window (hw : ScalarWindow d D U B M θ H L A T r y χ) (hy : y ≤ b)
    (hs : Schedule (H^r) c η δ) (ha : 0 < a) (he : 0 ≤ b)
    (he₁ : 3*b ≤ 1) (he₂ : 3*b < a^2)
    (h₀ : |iteratedDeriv 2 χ.m 0 + 2*a^2| ≤ b)
    (h₁ : (χ.m (high c η δ)+χ.m (low c η δ))/2 = a^2*δ^2*min η 0*χ.s (c*δ))
    (h₂ : (∫ y in (-1:ℝ)..1, deriv χ.m (c*δ+y*width δ η))/2 =
      a^2*δ^2*min η 0*deriv χ.s (c*δ)) :
    Scale χ (H^r) a c η δ (3*b) := by
  obtain ⟨⟨_,_,hb⟩,_,_,_,_,_,hh⟩ := hw
  have hm : ∀ t, |t| ≤ H^r → ContDiffAt ℝ ∞ χ.m t := fun _ ht => (hb.2.1 _ ht).1
  have ht₀ : |(0:ℝ)| ≤ H^r := by
    rw [abs_zero]
    exact (abs_nonneg _).trans hs.center_lt.le
  have hf := (hh _ hs.center_lt.le).2.2.2.2
  refine ⟨hs,ha,by positivity,he₁,he₂,⟨?_,?_⟩,encode hs hm hf.1 hf.2.1 h₁ h₂,?_⟩
  · intro t ht
    obtain ⟨hs',hp,_⟩ := (hh t ht).2.2.2.2
    exact (hm t ht).div hs' hp.ne'
  · intro t ht
    exact curvature_bound ((hh t ht).2.2.2.2.2.2.2.trans hy) ((hh 0 ht₀).2.2.2.1.trans hy) h₀
  intro t ht
  obtain ⟨hs',hp,hc,_⟩ := (hh t ht).2.2.2.2
  exact ⟨hs',hp,hc.trans (by linarith only [he,hy])⟩


variable {F : ℝ → ℂ → ℂ} {I : ℕ → ℕ} {q : Code} {u : Controls}
  {X : ℕ → Controls → ScalarChart N}

theorem window (hd : Geometry d) (hh : 0 < p.H i) (ha : 0 < a)
    (hw : ScalarWindow d D U B M θ (p.H i) p.L A T r y (X i u))
    (hg : GraphSpectrum d U (p.H i) p.L T r R (X i u) F)
    (hn : Count d (p.H i) (U (p.H i)) (Iio (-((p.H i)^p.L/2))) n)
    (ht : Targets p X a ε q u i) (hp : 0 < ε*p.nu i)
    (hs : 2*(ε*p.nu i) < s) (hs' : s < (p.H i)^r)
    (hy : y ≤ b) (he : 0 ≤ b) (he₁ : 3*b ≤ 1) (he₂ : 3*b < a^2)
    (h₀ : |iteratedDeriv 2 (X i u).m 0 + 2*a^2| ≤ b) :
    let δ := ε * p.nu i
    let P := chart (X i u) F ((p.H i)^R) (center q i) (kind q i) δ
    Diagram d D B M θ (p.H i) s (center q i) (kind q i) δ a (accuracy a (3*b)) n P ∧
      ∀ t : ℝ, |t| ≤ s → ∀ x, root (center q i) (kind q i) δ t x →
        OnlyLevel d (timeH (p.H i) t) (P.lift t x) ((p.H i)^p.L/3) (P.level t x) := by
  have hsch : Schedule ((p.H i)^r) (center q i) (kind q i) (ε*p.nu i) :=
    ⟨abs_le.mpr (q i).1.property,abs_le.mpr (q i).2.property,hp,hs.trans hs'⟩
  have h := scale_of_window hw hy hsch ha he he₁ he₂ h₀ ht.1 ht.2
  obtain ⟨⟨j,hj,hb⟩,_,hm,_,_,_,hf⟩ := hw
  have hnj : j = n := hj.unique hn
  subst j
  refine h.diagram hd hh hs' hb (fun t hl => readout hh hg hl) fun t hl => ?_
  exact widen_estimates hh ((Real.rpow_pos_of_pos hh A).trans_le hm)
    (hf t hl).2.2.1 (by linarith only [he,hy])

end Corner.Prescription

module
public import Resonant.Quartic.Inverse

@[expose] public noncomputable section
namespace Corner.Quartic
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


lemma sources (hd : Strip.Valid M h) (hf : rapidWave f) :
    rapidWave (sourceK M h f) ∧ rapidWave (sourceW M h f) := by
  have hk := hd.mult_rapid hf
  refine ⟨mul_rapid hk (star_rapid hf),?_⟩
  unfold sourceW
  simp only [sq]
  exact hd.mult_rapid (mul_rapid hf hf)

lemma two (hf : rapidWave f) (a b : ℂ) : rapidWave (twoWave f a b) :=
  add_rapid (smul_rapid hf a) (smul_rapid (star_rapid hf) (star b))

structure Allowed (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) : Prop where
  calibration : Calibrated v
  valid : Strip.Valid M h
  zero : Gap v M h 0
  twice : Gap v M h (2*m)

lemma Allowed.real (R : Allowed v M h m) (hf : rapidWave f) :
    ∃! Q, RealQuartic v M h m f Q := by
  obtain ⟨hk,hw⟩ := sources R.valid hf
  obtain ⟨a,ha⟩ := pairing R.calibration R.valid R.zero.regular hk
  obtain ⟨b,hb⟩ := pairing R.calibration R.valid R.twice.regular hw
  refine ⟨_,⟨a,b,ha.1,hb.1,rfl⟩,?_⟩
  rintro _ ⟨p,q,hp,hq,rfl⟩
  rw [ha.2 _ hp,hb.2 _ hq]

lemma Allowed.coefficients (R : Allowed v M h m) (hf : rapidWave f) :
    ∃ B C, Coefficients v M h m f B C ∧
      ∀ b c, Coefficients v M h m f b c → b = B ∧ c = C := by
  obtain ⟨hk,hw⟩ := sources R.valid hf
  obtain ⟨a,ha⟩ := pairing R.calibration R.valid R.zero.regular hk
  obtain ⟨b,hb⟩ := pairing R.calibration R.valid R.zero.regular hw
  obtain ⟨c,hc⟩ := pairing R.calibration R.valid R.twice.regular hk
  obtain ⟨d,hd⟩ := pairing R.calibration R.valid R.twice.regular hw
  refine ⟨_,_,⟨a,b,c,d,ha.1,hb.1,hc.1,hd.1,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨p,q,r,s,hp,hq,hr,hs,rfl,rfl⟩
  rw [ha.2 _ hp,hb.2 _ hq,hc.2 _ hr,hd.2 _ hs]
  exact ⟨rfl,rfl⟩

theorem centers (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hw : Waves v M L ψ) (hs : SeparateDegrees v M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      Allowed v M h m ∧ rapidWave (ψ h n m) := by
  filter_upwards [Strip.valid hm,gaps hv hm ht hw hs] with h hd he n m hc
  obtain ⟨hf,hg⟩ := he n m hc
  have := hc.2.1
  exact ⟨⟨hv,hd,hg 0 (by omega),hg (2*m) (by omega)⟩,hf.1⟩


end Corner.Quartic

module
public import Resonant.FibreMultiplier.Bounds
public import Resonant.FibreMultiplier.Definitions
public import Resonant.Quartic.Values
public import Resonant.Quartic.Limit
public import Resonant.Quartic.One

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.Quartic.Values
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

lemma axial_sources (hd : Strip.Valid M h) (hf : rapidWave f) :
    rapidWave (axial_sourceK M h f) ∧ rapidWave (axial_sourceW M h f) := by
  have hk := hd.axial_mult_rapid hf
  refine ⟨mul_rapid hk (star_rapid hf),?_⟩
  unfold axial_sourceW
  simp only [sq]
  exact hd.axial_mult_rapid (mul_rapid hf hf)

lemma Allowed.axial_real (R : Allowed v M h m) (hf : rapidWave f) :
    ∃! Q, AxialRealQuartic v M h m f Q := by
  obtain ⟨hk,hw⟩ := axial_sources R.valid hf
  obtain ⟨a,ha⟩ := pairing R.calibration R.valid R.zero.regular hk
  obtain ⟨b,hb⟩ := pairing R.calibration R.valid R.twice.regular hw
  refine ⟨_,⟨a,b,ha.1,hb.1,rfl⟩,?_⟩
  rintro _ ⟨p,q,hp,hq,rfl⟩
  rw [ha.2 _ hp,hb.2 _ hq]
end Corner.Quartic

-- Fibre-weighted version of Resonant.Quartic.Limit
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

lemma axial_average_positive (hm : ModelSmooth M) : 0 < avg (fun x => (FibreMultiplier.leading M x)^2) := by
  obtain ⟨_,hd⟩ := (Strip.valid hm).exists
  have hp (x : ℝ) : 0 < FibreMultiplier.leading M x  :=
    mul_pos (FibreMultiplier.pos _ _ _) (div_pos (sq_pos_of_pos (hd.pos _)) (hd.zero_pos _))
  exact div_pos (intervalIntegral.integral_pos Meridian.positive
    (hd.axial_nzero_smooth.continuous.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨0,left_mem_Icc.mpr Meridian.positive.le,sq_pos_of_pos (hp _)⟩) Meridian.positive

lemma axial_unique_bstar (hv : Calibrated v) (ha : AxialBstar v M a) (hb : AxialBstar v M b) : a = b := by
  obtain ⟨p,q,hp,hq,rfl,_⟩ := ha
  obtain ⟨r,t,hr,ht,rfl,_⟩ := hb
  rw [moment_unique hv le_rfl (by norm_num) hp hr,
    moment_unique hv (by norm_num) (by norm_num) hq ht]

theorem axial_bstar (hv : Calibrated v) (hm : ModelSmooth M) : ∃! b, AxialBstar v M b := by
  obtain ⟨h₀,J,hJ,hs⟩ := cubicSign v hv
  have hd : 4*J 0+2*J 4 < 0 := by
    have ha := hv.a_pos
    have ht : -(29*(∫ s, v.φ s ^ 3)^2)/(24*v.a) < 0 :=
      div_neg_of_neg_of_pos (by have := sq_pos_of_pos h₀; linarith) (by positivity)
    linarith only [hs,ht]
  have hb : AxialBstar v M (-avg (fun x => (FibreMultiplier.leading M x)^2) * (4*J 0+2*J 4)) :=
    ⟨J 0,J 4,hJ 0 le_rfl (by norm_num),hJ 4 (by norm_num) (by norm_num),rfl,
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (axial_average_positive hm)) hd⟩
  exact ⟨_,hb,fun _ h => axial_unique_bstar hv h hb⟩
end Corner.Quartic

-- Fibre-weighted version of Resonant.Quartic.One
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
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

def axial_forcing (M : Cylinder) (h : ℝ) (ξ : Wave) (s : ℂ) :=
  axial_sourceW M h (realWave ξ s)

lemma axial_force_rapid (hd : Strip.Valid M h) (hf : rapidWave ξ) (s : ℂ) :
    rapidWave (axial_forcing M h ξ s) :=
  (axial_sources hd (add_rapid (smul_rapid hf s) (star_rapid (smul_rapid hf s)))).2

lemma axial_one_iff :
    AxialOneQuartic v M h ξ s a ↔
      ∃ u, Restricted v M h 0 ξ (axial_forcing M h ξ s) u ∧
        bracket (axial_forcing M h ξ s) u = -(a:ℂ) :=
  ⟨fun ⟨u,hu,he,hh⟩ => ⟨u,⟨hu,he⟩,hh⟩,fun ⟨u,hu,hh⟩ => ⟨u,hu.1,hu.2,hh⟩⟩

lemma Isolated.axial_one (I : Isolated v M L h c n 0 ξ) (s : ℂ) :
    ∃! a, AxialOneQuartic v M h ξ s a := by
  let f := axial_forcing M h ξ s
  have hf := axial_force_rapid I.valid I.frame.1 s
  obtain ⟨u,hu,he⟩ := I.restricted hf
  have hv := I.value hf hu
  refine ⟨-(bracket f u).re,axial_one_iff.mpr ⟨u,hu,by rw [Complex.ofReal_neg,neg_neg]; exact hv⟩,?_⟩
  intro a ha
  obtain ⟨w,hw,hg⟩ := axial_one_iff.mp ha
  rw [he _ hw] at hg
  unfold f
  rw [hg,Complex.neg_re,Complex.ofReal_re,neg_neg]
end Corner.Quartic

module
public import Resonant.Quartic.Low
public import Resonant.Cubic.Result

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


lemma average_positive (hm : ModelSmooth M) : 0 < avg (fun x => (Nzero M x)^2) := by
  obtain ⟨_,hd⟩ := (Strip.valid hm).exists
  have hp (x : ℝ) : 0 < Nzero M x := div_pos (sq_pos_of_pos (hd.pos _)) (hd.zero_pos _)
  exact div_pos (intervalIntegral.integral_pos Meridian.positive
    (hd.nzero_smooth.continuous.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨0,left_mem_Icc.mpr Meridian.positive.le,sq_pos_of_pos (hp _)⟩) Meridian.positive

lemma moment_unique (hv : Calibrated v) (ht : 0 ≤ t) (hne : t ≠ 1)
    (hp : ResolventMoment v t p) (hq : ResolventMoment v t q) : p = q := by
  obtain ⟨f,hf,_,rfl⟩ := hp
  obtain ⟨g,hg,_,rfl⟩ := hq
  rw [hf.unique hg (hv.no_level ht hne)]

lemma unique_bstar (hv : Calibrated v) (ha : Bstar v M a) (hb : Bstar v M b) : a = b := by
  obtain ⟨p,q,hp,hq,rfl,_⟩ := ha
  obtain ⟨r,t,hr,ht,rfl,_⟩ := hb
  rw [moment_unique hv le_rfl (by norm_num) hp hr,
    moment_unique hv (by norm_num) (by norm_num) hq ht]

theorem bstar (hv : Calibrated v) (hm : ModelSmooth M) : ∃! b, Bstar v M b := by
  obtain ⟨h₀,J,hJ,hs⟩ := cubicSign v hv
  have hd : 4*J 0+2*J 4 < 0 := by
    have ha := hv.a_pos
    have ht : -(29*(∫ s, v.φ s ^ 3)^2)/(24*v.a) < 0 :=
      div_neg_of_neg_of_pos (by have := sq_pos_of_pos h₀; linarith) (by positivity)
    linarith only [hs,ht]
  have hb : Bstar v M (-avg (fun x => (Nzero M x)^2) * (4*J 0+2*J 4)) :=
    ⟨J 0,J 4,hJ 0 le_rfl (by norm_num),hJ 4 (by norm_num) (by norm_num),rfl,
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (average_positive hm)) hd⟩
  exact ⟨_,hb,fun _ h => unique_bstar hv h hb⟩


end Corner.Quartic

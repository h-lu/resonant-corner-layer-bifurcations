module
public import Resonant.Orbit.Bounded

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}
open scoped BoundedContinuousFunction ENNReal
variable {F G : Plane → ℝ}


lemma abs_it (hx : x ≠ 0) (i : ℕ) :
    |iteratedDeriv (i+1) (fun t : ℝ => |t|) x| ≤ 1 := by
  have hi : |iteratedDeriv (i+1) (id : ℝ → ℝ) x| ≤ 1 := by
    rw [iteratedDeriv_succ',show deriv (id : ℝ → ℝ) = (fun _ => 1) from deriv_id'',iteratedDeriv_const]
    split <;> simp
  rcases lt_or_gt_of_ne hx with hx|hx
  · have hh : (fun t : ℝ => |t|) =ᶠ[𝓝 x] -id :=
      (gt_mem_nhds hx).mono fun t ht => abs_of_neg ht
    rwa [hh.iteratedDeriv_eq,iteratedDeriv_neg,abs_neg]
  · have hh : (fun t : ℝ => |t|) =ᶠ[𝓝 x] id :=
      (lt_mem_nhds hx).mono fun t ht => abs_of_pos ht
    rwa [hh.iteratedDeriv_eq]

lemma potential_bound {V : Line} (hV : Matched V) (i : ℕ) :
    ∃ C > 0, ∀ z, |iteratedDeriv (i+1) V z| ≤ C := by
  obtain ⟨v,hv⟩ := normalProfiles
  have ht := (hv.2.2.2.1 V hV).2.2.2
  obtain ⟨C,hC,R,hR,hb⟩ := ht (i+1) 1 one_pos
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (hV.smooth.continuous_iteratedDeriv (i+1) (by simp)).continuousOn
  refine ⟨C + |B| + 1,by positivity,fun z => ?_⟩
  by_cases hz : |z| ≤ R
  · have h := hB _ (abs_le.mp hz)
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self B]
  have hn := abs_pos.mp (hR.trans (not_le.mp hz))
  have ha : ContDiffAt ℝ ∞ (fun t : ℝ => |t|) z :=
    contDiffAt_id.abs hn
  have hk := hb z (lt_of_not_ge hz)
  rw [iteratedDeriv_fun_sub ((hV.smooth.of_le (by simp)).contDiffAt) (ha.of_le (by simp))] at hk
  have he : Real.exp (-1*|z|) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hh := (abs_le.mp (abs_it hn i))
  have hh' := abs_le.mp (hk.trans (mul_le_of_le_one_right hC.le he))
  rw [abs_le]
  constructor <;> linarith [abs_nonneg B]

def difference (S : Scale) (a : ℝ) (p : Plane) := S.L.potential (a+p.1) - S.L.potential p.1

lemma difference_uniform (S : Scale) : Uniform (difference S) := by
  have hS := S.L.valid
  have h := hS.smooth
  refine ⟨(h.comp (contDiff_fst.add (contDiff_fst.comp contDiff_snd))).sub
    (h.comp (contDiff_fst.comp contDiff_snd)),?_⟩
  rintro (_|i) u
  · obtain ⟨C,hC,hb⟩ := hS.2.2
    refine ⟨2*C+|u|+1,by positivity,?_⟩
    filter_upwards [Metric.ball_mem_nhds u one_pos] with v hv p
    rw [Metric.mem_ball,Real.dist_eq] at hv
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,difference]
    have hx := abs_abs_sub_abs_le_abs_sub (v+p.1) p.1
    rw [add_sub_cancel_right] at hx
    have hv' := abs_sub_abs_le_abs_sub v u
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hb (v+p.1)),abs_le.mp (hb p.1),abs_le.mp hx]
  · obtain ⟨C,hC,hb⟩ := potential_bound hS i
    refine ⟨C,hC.le,Eventually.of_forall fun v p => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    unfold difference
    rw [iteratedDeriv_fun_sub (f := fun t => S.L.potential (t+p.1)) ((h.comp (contDiff_id.add contDiff_const)).of_le
      (by simp) |>.contDiffAt) contDiffAt_const,iteratedDeriv_const,ite_eq_right (Nat.succ_ne_zero _),
      sub_zero,iteratedDeriv_comp_add_const]
    exact hb _



def translatedField (F : Plane → ℝ) (p q : Plane) := F (p+q)

lemma slab_uniform (hF : Strip.Slab h F) : Uniform (translatedField F) := by
  refine ⟨hF.smooth.comp (contDiff_fst.add contDiff_snd),fun i _ => ?_⟩
  obtain ⟨C,hC,hb⟩ := hF.decay i 0
  refine ⟨C,hC.le,Eventually.of_forall fun p q => ?_⟩
  unfold translatedField
  rw [iteratedFDeriv_comp_add_right]
  simpa only [pow_zero,one_mul] using hb (p+q).1 (p+q).2

lemma mult_smooth (hF : Strip.Slab h F) :
    ContDiff ℝ ∞ (fun p => Strip.mult (translatedField F p)) := (slab_uniform hF).mult

lemma mult_difference (S : Scale) :
    ContDiff ℝ ∞ (fun t => Strip.mult (difference S t)) := (difference_uniform S).mult

lemma Uniform.good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → Plane → ℝ}
    (hG : Uniform G) (v : E) : Strip.Good (G v) := by
  obtain ⟨C,_,hc⟩ := hG.locally v
  exact Strip.good_of_bound (hG.bcf v).continuous (fun p => by
    simpa only [Real.norm_eq_abs] using hc.self_of_nhds p)


end Corner.Orbit

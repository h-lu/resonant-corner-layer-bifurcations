module
public import Resonant.PacketBounds.Control

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}
variable {D : Cylinder} {V : Strip.Field} {p : Strip.Plane}


def background (D : Cylinder) (p : Strip.Plane) := Nzero D p.2
def variation (D : Cylinder) (h : ℝ) (p : Strip.Plane) :=
  (Strip.valB D h p)^2 / Strip.valU D h p - Nzero D p.2

lemma angular_bound (hv : ContDiff ℝ ∞ V) (hp : Strip.Periodic V)
    (hz : ∀ z, (fun p => V (p + (z,0))) = V) (d : List Words.Letter) :
    ∃ C ≥ (0:ℝ), ∀ p, |GraphBounds.shift d V p| ≤ C := by
  induction d generalizing V with
  | nil =>
    have ht : Continuous (fun x => V (0,x)) :=
      hv.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := period)).exists_bound_of_continuousOn
      ht.continuousOn
    refine ⟨C,(norm_nonneg _).trans (hC 0 ⟨le_rfl,Meridian.positive.le⟩),fun p => ?_⟩
    obtain ⟨x,hx,he⟩ := (hp 0).exists_mem_Ico₀ Meridian.positive p.2
    have hi : V p = V (0,p.2) := by
      simpa only [Prod.mk_add_mk,zero_add,add_zero,Prod.mk.eta] using
        congrFun (hz p.1) (0,p.2)
    rw [GraphBounds.shift,hi,show V (0,p.2) = V (0,x) from he,← Real.norm_eq_abs]
    exact hC _ (Ico_subset_Icc_self hx)
  | cons a d ih =>
    refine ih ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      (hp.deriv (Words.dir a)) (fun z => ?_)
    funext p
    rw [Words.slope,← fderiv_comp_add_right,hz,Words.slope]

lemma background_symbol (hm : ModelSmooth D) (R : Regime ι) :
    GraphBounds.Symbol R (fun _ => background D) := by
  obtain ⟨h,hd⟩ := (Strip.valid hm).exists
  have hs : ContDiff ℝ ∞ (background D) := hd.nzero_smooth.comp contDiff_snd
  refine ⟨Eventually.of_forall fun _ => ⟨hs,fun _ hf => hd.nzero_mul hf⟩,fun d => ?_⟩
  obtain ⟨C,hC,hb⟩ := angular_bound hs (fun _ => hd.nzero_per)
    (fun z => funext fun p => by simp [background]) d
  exact ⟨_,Variation.Growth.const hC,Eventually.of_forall fun _ => hb⟩

lemma variation_symbol (hm : ModelSmooth D) (R : Regime ι) :
    GraphBounds.Symbol R (fun i => Strip.mask D (R.h i) (variation D (R.h i))) := by
  have hf := Strip.frame hm
  have hs : TubeJets.Controlled R (fun i p =>
      (Strip.valB D (R.h i) p)^2 / Strip.valU D (R.h i) p) := by
    have he (h : ℝ) (p : Strip.Plane) :
        Band.src D (Band.rescale h p) = (Strip.valB D h p)^2 / Strip.valU D h p := by
      rw [Band.src,TubeJets.val_b_point]
      change _ / D.U (h * p.1 * D.a p.2) p.2 = _
      rw [mul_right_comm]
      rfl
    simpa only [he] using TubeJets.smooth (Band.src_smooth hf) R
  obtain ⟨h,hd⟩ := (Strip.valid hm).exists
  have hb : Band.Smooth (background D) :=
    ⟨fun _ => hd.nzero_per,Eventually.of_forall fun _ _ =>
      (hd.nzero_smooth.comp contDiff_snd).contDiffAt⟩
  refine TubeJets.symbol ((TubeJets.cutoff hf R).mul (hs.sub (TubeJets.smooth hb R))) ?_
  filter_upwards [R.down.eventually (Strip.valid hm)] with i hi
  exact (((hi.vb.pow 2).div hi.vu (fun _ hp => (hi.valU_pos hp).ne')).sub hi.nzero_in).masked hi

lemma multiplied (hm : ModelSmooth D) (hf : Local R F) :
    Local R (fun i z x => (multiplier D (R.h i) z x:ℂ) * F i z x) := by
  refine ((hf.symbol (background_symbol hm R)).add (hf.symbol (variation_symbol hm R))).congr ?_
  filter_upwards with i
  funext z x
  simp only [multiplier,Strip.asWave,Strip.mask,background,variation,Strip.valB,Strip.valU,
    Strip.radius,Pi.add_apply,Pi.mul_apply]
  push_cast
  ring

end Corner.PacketBounds

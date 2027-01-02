module
public import Resonant.Directional.Room

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}


lemma match_scaled (hd : 0 < δ) {d : Data N} {x : ℝ}
    (hw : matchWave B d U χ H δ t x) :
    (δ^4)⁻¹ • waveD B χ t x = ScalarModel.W (parD B d U χ H δ t,x/δ^5) := by
  have he : δ^4 • ScalarModel.W (parD B d U χ H δ t,x/δ^5) = waveD B χ t x :=
    (ScalarModel.answer_args (M := massD B χ t) (b := χ.b t) (T := opD B d U χ H t)
      (v := vecD B χ t) (e := errD B d U H t) (l := pair B (vecD B χ t)) (x := x) hd.ne').trans hw
  rw [← he,inv_smul_smul₀ (pow_ne_zero _ hd.ne')]

namespace Room
variable (s : Room B R L A₀ K T p β f)
include s

lemma domain : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ times R p i,
    ScalarModel.Domain (pars B R f K i a t) ((R.h i ^ K)^5) (spans B R f K i a t)
      (R.h i ^ T) (R.h i ^ L) (R.h i ^ β) := by
  apply ((s.params K 0).base.prod (s.span K 0).base).stable
    (P := fun i v => ScalarModel.Domain v.1 ((R.h i ^ K)^5) v.2 (R.h i^T) (R.h i^L) (R.h i^β))
  apply over_iff.mpr
  filter_upwards [s.interior] with i hi t ht
  have ht' : ContinuousAt (fun z : ScalarModel.Param (X B) × ℝ => (z.1,(R.h i ^ K)^5,z.2))
      (pars B R f K i 0 t,spans B R f K i 0 t) :=
    continuousAt_fst.prodMk_nhds (continuousAt_const.prodMk_nhds continuousAt_snd)
  have hu := hi t ht
  unfold ScalarModel.Interior at hu
  exact ht'.eventually hu

lemma critical : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ times R p i,
    |(ScalarModel.form (X B)).center (pars B R f K i a t) ((R.h i ^ K)^5)| ≤ R.h i ^ T := by
  apply (s.params K 0).base.stable (P := fun i v =>
    |(ScalarModel.form (X B)).center v ((R.h i^K)^5)| ≤ R.h i ^ T)
  apply over_iff.mpr
  have hh := s.origin.eventually ((ScalarModel.form (X B)).crit.reg.eventually (by simp))
  filter_upwards [s.center,over_iff.mp hh] with i hi hj t ht
  have hc := ((hj _ ht).continuousAt.const_mul ((R.h i^K)^5)).abs
  exact hc.eventually (Iic_mem_nhds (hi t ht))

lemma small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ z ∈ panel R p T i,
      ‖((R.h i^K)^4)⁻¹ • waves B f i a z‖ < c ∧ ‖waves B f i a z‖ ≤ R.h i ^ L / 8 := by
  apply s.wave.stable (P := fun i w =>
    ‖((R.h i^K)^4)⁻¹ • w‖ < c ∧ ‖w‖ ≤ R.h i ^ L / 8)
  apply over_iff.mpr
  filter_upwards [R.pos,s.fixed,s.tests hc] with i hp hi ht z hz
  obtain ⟨hm,hs⟩ := hi z hz
  have he : ‖((R.h i^K)^4)⁻¹ • waves B f i 0 z‖ < c :=
    (congrArg norm (match_scaled (Real.rpow_pos_of_pos hp _) hm)).trans_lt
      (ht.self_of_nhds _ hz).wave
  exact ((continuousAt_id.const_smul ((R.h i^K)^4)⁻¹).norm.eventually (gt_mem_nhds he)).and
    (continuousAt_id.norm.eventually (Iic_mem_nhds hs))

lemma ready {c : ℝ} (hc : 0 < c) (hu : Uniqueness B c) :
    ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ times R p i, Ready B
      ((f i).data a) ((f i).ref a) ((f i).graph a) (R.h i) L T (R.h i ^ K) β c t := by
  filter_upwards [s.slices,R.pos,s.regular K,s.domain,s.critical,s.tests hc,s.small hc]
    with i hs hp hr hd hi ht hw
  filter_upwards [hs,hr,hd,hi,ht,hw] with a hs hr hd hi ht hw t h
  exact ⟨hs t h,hu,Real.rpow_pos_of_pos hp _,(hr t h).1,(hr t h).2,hd t h,hi t h,
    fun x hx => ht (t,x) ⟨h,abs_le.mp hx⟩,fun x hx => hw (t,x) ⟨h,abs_le.mp hx⟩⟩

lemma spectrum :
    ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ),
      let d := (f i).data a
      let U := (f i).ref a
      let χ := (f i).graph a
      GraphSpectrum d U (R.h i) L T p β (completeChart B d U χ (R.h i) (R.h i^K))
        (completeLevel B d U χ (R.h i) (R.h i^K)) := by
  obtain ⟨c,hc,hu⟩ := Quadratic.uniqueness (𝕜 := ℝ) (A := X B)
  exact (s.ready hc hu).mono fun _ hi => hi.mono fun _ ha => ready_spectrum ha

end Room
end Corner.Directional

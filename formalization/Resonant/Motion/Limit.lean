module
public import Resonant.OpTime.Levels

@[expose] public noncomputable section
namespace Corner.Motion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Rayleigh
variable {F : ℝ → Op S} {g : Line} {l : Ultrafilter ℝ} {W : ℝ → graph S.A}


def Mode (T : Op S) (a : ℝ) (u : graph S.A) :=
  T u = (a:ℂ) • dual S (J S.A u)

lemma unit (ha : Rayleigh.Ordered T n a) : ∃ u, ‖u‖ = 1 ∧ Mode T a u := by
  obtain ⟨P,R,rfl,rfl⟩ := ha
  have hn : R.vec n ≠ 0 := by
    intro h
    exact R.basis.orthonormal.ne_zero n ((R.image n).symm.trans (by rw [h,map_zero]))
  refine ⟨(‖R.vec n‖:ℂ)⁻¹ • R.vec n,?_,(R.eig n).scale _⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

lemma residual (P : Problem S) (hu : Mode T a u) :
    P.R u = ((a+P.shift:ℝ):ℂ) • dual S (J S.A u) + (P.T-T) u := by
  change P.T u + (P.shift:ℂ) • dual S (J S.A u) = _
  rw [sub_apply,show T u = _ from hu,Complex.ofReal_add,add_smul]
  abel

lemma applied (hF : Tendsto F l (𝓝 T)) (hu : Tendsto W l (𝓝 u)) :
    Tendsto (fun t => F t (W t)) l (𝓝 (T u)) := by
  have hc : Continuous (fun p : Op S × graph S.A => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (T,u)).comp (hF.prodMk_nhds hu)

lemma cluster (hF : Tendsto F l (𝓝 P.T)) (hg : Tendsto g l (𝓝 a))
    (hw : ∀ᶠ t in l, ‖W t‖ = 1 ∧ Mode (F t) (g t) (W t)) :
    ∃ u : graph S.A, Tendsto W l (𝓝 u) ∧ ‖u‖ = 1 ∧ P.Eigen a u := by
  have hc := IsCompactOperator.isCompact_closure_image_closedBall
    (f := (J S.A).toLinearMap) (Meridian.compact S) 1
  have hb : ∀ᶠ t in l, J S.A (W t) ∈ closure ((J S.A).toLinearMap '' closedBall 0 1) := by
    filter_upwards [hw] with t ht
    exact subset_closure (mem_image_of_mem _ (by rw [mem_closedBall,dist_zero_right,ht.1]))
  obtain ⟨z,_,hz⟩ := hc.ultrafilter_le_nhds (l.map fun t => J S.A (W t)) (le_principal_iff.mpr hb)
  have ht : Tendsto (fun t => J S.A (W t)) l (𝓝 z) := hz
  have he : Tendsto (fun t => (P.T-F t) (W t)) l (𝓝 0) := by
    have hn : Tendsto (fun t => ‖P.T-F t‖) l (𝓝 0) := by
      have hc : Continuous (fun A : Op S => dist P.T A) := continuous_const.dist continuous_id
      have hd := (hc.tendsto P.T).comp hF
      rw [dist_self] at hd
      exact hd.congr' (Eventually.of_forall fun t => dist_eq_norm P.T (F t))
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [hw] with t hy
    exact ((P.T-F t).le_opNorm (W t)).trans_eq (by rw [hy.1,mul_one])
  have hy := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hg.add_const P.shift)).smul ((dual S).continuous.continuousAt.tendsto.comp ht)
  have hv := (hy.add he).congr' (f₂ := fun t => P.R (W t))
    (hw.mono fun _ hi => (residual P hi.2).symm)
  let u := P.R.inverse (((a+P.shift:ℝ):ℂ) • dual S z + 0)
  have hu : Tendsto W l (𝓝 u) :=
    ((P.R.inverse.continuous.tendsto _).comp hv).congr' (Eventually.of_forall fun _ => P.cancel _)
  refine ⟨u,hu,tendsto_nhds_unique hu.norm
    (tendsto_const_nhds.congr' (hw.mono fun _ hi => hi.1.symm)),?_⟩
  have hx := ((J S.A).continuous.tendsto u).comp hu
  have hq := (Complex.continuous_ofReal.continuousAt.tendsto.comp hg).smul
    ((dual S).continuous.continuousAt.tendsto.comp hx)
  exact tendsto_nhds_unique ((applied hF hu).congr' (hw.mono fun _ hi => hi.2)) hq

end Corner.Motion

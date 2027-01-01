module
public import Resonant.Zoom.Boot

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

variable {U : Ultrafilter ι} {α : Type} {p : Filter α} {I : α → ι} {Y : α → E N}



lemma cluster {X : Type*} [TopologicalSpace X] {S : Set X} {a : ι → X}
    (hc : IsCompact S) (ha : ∀ᶠ i in U, a i ∈ S) :
    ∃ x ∈ S, Tendsto a (U : Filter ι) (𝓝 x) := by
  obtain ⟨x,hx,ht⟩ := hc.ultrafilter_le_nhds (U.map a) (le_principal_iff.mpr ha)
  exact ⟨x,hx,ht⟩

def limF (U : Ultrafilter ι) (A : ι → Field N) (x : E N) :=
  limUnder (U : Filter ι) (fun i => A i x)

lemma Bdd.lim (ha : Bdd U A) (x : E N) :
    Tendsto (fun i => A i x) (U : Filter ι) (𝓝 (limF U A x)) := by
  obtain ⟨C,_,hC⟩ := ha ‖x‖
  obtain ⟨b,_,hb⟩ := cluster (a := fun i => A i x) (U := U) (isCompact_Icc (a := -C) (b := C))
    (hC.mono fun _ hi => abs_le.mp (hi x le_rfl))
  unfold limF
  rw [hb.limUnder_eq]
  exact hb

lemma BoundedJets.lip (h : BoundedJets l A) (x : E N) :
    ∃ C > (0 : ℝ), ∀ᶠ i in l, ∀ y ∈ closedBall x 1, |A i y - A i x| ≤ C*‖y-x‖ := by
  obtain ⟨C,hc,hC⟩ := h.1.gradient h.bdd h.delta.bdd (‖x‖+1)
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,h.1 (‖x‖+1)] with i hi he y hy
  have hsub (z) (hz : z ∈ closedBall x 1) : ‖z‖ ≤ ‖x‖ + 1 := by
    rw [mem_closedBall,dist_eq_norm] at hz
    linarith [norm_sub_norm_le z x]
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (he z (hsub z hz)).differentiableAt (by simp))
    (fun z hz => hi _ (hsub z hz)) (mem_closedBall_self zero_le_one) hy

lemma BoundedJets.tend (h : BoundedJets U A) (hi : Tendsto I p U)
    (hy : Tendsto Y p (𝓝 x)) :
    Tendsto (fun t => A (I t) (Y t)) p (𝓝 (limF U A x)) := by
  obtain ⟨C,_,hC⟩ := h.lip x
  have h0 := (h.bdd.lim x).comp hi
  have he : Tendsto (fun t => A (I t) (Y t) - A (I t) x) p (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    have ht := (hy.sub_const x).norm.const_mul C
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((hi.eventually hC).and (hy.eventually (closedBall_mem_nhds _ zero_lt_one)) |>.mono
        fun t ht => ht.1 _ ht.2) (by simpa using ht)
  simpa [Function.comp_def] using he.add h0

lemma BoundedJets.cts (h : BoundedJets U A) : Continuous (limF U A) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,_,hC⟩ := h.lip x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun y => C*‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y => C*‖y-x‖) by fun_prop).tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
  rw [Real.norm_eq_abs]
  exact le_of_tendsto ((h.bdd.lim y).sub (h.bdd.lim x)).abs (hC.mono fun _ hi => hi y hy)

end Corner.Zoom


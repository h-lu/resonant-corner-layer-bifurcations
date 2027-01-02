module
public import Resonant.Nonlinear.Extend

/-! Values and tests on the physical closure. A constant offset will
put the solution away from zero in the bounded-coefficient bootstrap. -/
@[expose] public noncomputable section
namespace Corner.Nonlinear
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {N : ℕ} {d : Data N} {hd : Geometry d} {u : Space hd}
  {Ω : Set (E N)} {a v e : E N} {r : ℝ} {V : Field N}
variable {f g : Field N} {z w : Space hd}

lemma le_closed (hd : Geometry d) (hf : ContinuousOn f d.closed) (hg : ContinuousOn g d.closed)
    (h : f ≤ᵐ[volume.restrict d.Ω] g) (x) (hx : x ∈ d.closed) : f x ≤ g x := by
  have ha := ContinuousOn.le_of_ae_le hd.isOpen (hf.mono subset_closure) (hg.mono subset_closure) h
  have : NeBot (𝓝[d.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact le_of_tendsto_of_tendsto ((hf x hx).mono subset_closure)
    ((hg x hx).mono subset_closure) (eventually_mem_nhdsWithin.mono ha)

lemma eq_closed (hd : Geometry d) (hf : ContinuousOn f d.closed) (hg : ContinuousOn g d.closed)
    (h : f =ᵐ[volume.restrict d.Ω] g) : Same d f g :=
  fun x hx => le_antisymm (le_closed hd hf hg h.le x hx) (le_closed hd hg hf h.ge x hx)

lemma classical_cont (hf : ClassicalField d f) : ContinuousOn f d.closed :=
  fun x hx => (hf.1 x hx).continuousAt.continuousWithinAt

lemma val (h : Represents z (fieldJet f)) : ⇑(J hd z) =ᵐ[volume.restrict d.Ω] f := by
  rw [J_val]; exact h.1

lemma grad (h : Represents z (fieldJet f)) : ⇑(G hd z) =ᵐ[volume.restrict d.Ω] gradient f := by
  rw [G_val]; exact h.2

lemma sub_classical (hf : ClassicalField d f) (hg : ClassicalField d g) :
    ClassicalField d (f-g) := by
  refine ⟨fun x hx => (hf.1 x hx).sub (hg.1 x hx),?_⟩
  intro x hx v hv
  have h := frontier_subset_closure hx
  rw [fderiv_sub ((hf.1 _ h).differentiableAt (by decide))
    ((hg.1 _ h).differentiableAt (by decide)),sub_apply,hf.2 _ hx v hv,hg.2 _ hx v hv,sub_zero]

lemma sub_rep (hf : ClassicalField d f) (hg : ClassicalField d g)
    (hz : Represents z (fieldJet f)) (hw : Represents w (fieldJet g)) :
    Represents (z-w) (fieldJet (f-g)) := by
  constructor
  · change ⇑(W1p.value (z-w)) =ᵐ[_] _
    rw [← J_val,map_sub]
    exact (Lp.coeFn_sub ..).trans ((val hz).sub (val hw))
  · change ⇑(W1p.gradient (z-w)) =ᵐ[_] _
    rw [← G_val,map_sub]
    refine (Lp.coeFn_sub ..).trans ?_
    filter_upwards [grad hz,grad hw,ae_restrict_mem hd.isOpen.measurableSet] with x hx hy hm
    rw [Pi.sub_apply,hx,hy]
    change _ = gradient (f-g) x
    apply ext_inner_right ℝ
    intro y
    rw [inner_sub_left,inner_gradient_left,inner_gradient_left,inner_gradient_left,
      fderiv_sub ((hf.1 _ (subset_closure hm)).differentiableAt (by decide))
        ((hg.1 _ (subset_closure hm)).differentiableAt (by decide)),sub_apply]

lemma const_classical (d : Data N) (A : ℝ) : ClassicalField d (fun _ => A) :=
  ⟨fun _ _ => contDiffAt_const,fun _ _ _ _ => by simp⟩

lemma const_rep (hd : Geometry d) (A : ℝ) :
    ∃ y : Space hd, Represents y (fieldJet (fun _ => A)) ∧ G hd y = 0 := by
  obtain ⟨y,hy⟩ := classical hd (f := fun _ => A) (fun _ _ => contDiffAt_const)
  refine ⟨y,hy,Lp.ext ?_⟩
  filter_upwards [grad hy,Lp.coeFn_zero (E N) 2 (volume.restrict d.Ω)] with x hx h0
  exact hx.trans ((gradient_const x A).trans h0.symm)

def WeakLap (u : Space hd) (f : Field N) :=
  ∀ w : Space hd, ⟪G hd u,G hd w⟫ + (∫ x in d.Ω, f x * J hd w x) = 0

lemma WeakLap.offset (hu : WeakLap u f) (hy : G hd z = 0) : WeakLap (u+z) f := by
  intro w
  rw [map_add,hy,add_zero]
  exact hu w

lemma WeakLap.linear (hu : WeakLap u f)
    (hV : Elliptic.Bounds hd.openSet (fun _ => 1) V)
    (he : ∀ᵐ x ∂volume.restrict d.Ω, V x * J hd u x = f x) (w : Space hd) :
    energyFormH1 (fun _ => 1) 0 V u w = 0 := by
  rw [hV.split,energyFormH1_zero_zero_eq_setIntegral]
  refine Eq.trans ?_ (hu w)
  congr 1
  · rw [G_val,G_val,L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact id_bilinear (W1p.gradient w x) (W1p.gradient u x)
  · rw [J_val] at he ⊢
    exact integral_congr_ae (he.mono fun x hx => congrArg (· * W1p.value w x) hx)

end Corner.Nonlinear

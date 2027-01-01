module
public import Resonant.Shear.Potential

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


variable {d₀ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}

lemma actual_error (hd : Geometry d₀) (hD : Label d₀ D) (hm : PlaneModel v d₀ D M)
    (hu : Reference v d₀ d₀.surface U) (hs : Summed v M d₀ d₀.surface U (fun x _ => M.γ x)) :
    ∃ e, Poly e ∧ ∀ᶠ q in Band.limit, actual M d₀ U q - 2*(v.lower q.p.1 / M.a q.p.2 ^ 2 +
      q.h * M.first q.p.1 q.p.2) = q.h^2 * e q := by
  obtain ⟨Y,hY⟩ := hu.2.2.2.1
  obtain ⟨C,_,hb⟩ := hY.2.2.2 1 0 0 0
  have H := frame hm.1
  apply scaled_error ((Poly.const C).mul (stretch_poly H))
  filter_upwards [tend.eventually hb,fit H] with q hh ht
  have hx : M.γ q.p.2 ∈ d₀.surface := hD.1 (hm.2.2.2.1 ▸ mem_range_self _)
  have hi := hh _ hx _ ht
  rw [← on_plane hd hD hm q,← hY.1 _ hx,hs.1 _ hY _ _ 0]
  change |actual M d₀ U q - 2*(Y 0 (M.γ q.p.2) (stretch M q) + q.h *
    Y 1 (M.γ q.p.2) (stretch M q))| ≤ _
  rw [← mul_assoc,mul_comm (q.h^2)]
  simpa only [actual,covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,
    Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,jetError,Finset.sum_range_succ,
    Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,pow_one,one_mul] using hi

lemma potential_lin (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D)
    (hm : PlaneModel v d₀ D M) :
    Lin (fun q => fV M q.h q.p - main v q) 0
      (fun q => Envelope.potential M q.p.2 q.p.1) := by
  have hall : Label d₀ d₀.surface := ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩
  obtain ⟨U,hu⟩ := RefBuild.single_reference hv hd hall
  have hs := hm.2.2.2.2.2 _ hall hD.1 U hu
  obtain ⟨e,he,h₁⟩ := model_error hs
  obtain ⟨d,hf,h₂⟩ := actual_error hd hD hm hu hs
  have H := frame hm.1
  have ha := (a_poly H).pow 2
  refine ⟨((Poly.const 2).mul ha).mul (first_poly hm.1),_,ha.mul (he.add hf),?_⟩
  filter_upwards [h₁,h₂] with q hx hy
  rw [v_eq H,zz_eq H hm.2.1,one_mul,scaled,sub_eq_iff_eq_add.mp hx,
    sub_eq_iff_eq_add.mp hy,main,Envelope.potential]
  have hp := H.pos q.p.2
  field_simp
  ring


end Corner.Shear

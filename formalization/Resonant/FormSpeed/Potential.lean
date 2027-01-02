module
public import Resonant.FormSpeed.Trace

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}
open Band Shear Asymptotics
variable {q : Band.Point} {W : Strip.Field} {u₀ : Point → ℝ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}


lemma pull_rate (hd : Geometry d₁) (hD : Label d₁ D) (hm : PlaneModel v d₁ D M)
    (hu : Reference v d₁ d₁.surface U) :
    Shear.Poly (obs (dot (pull M d₁ U))) := by
  obtain ⟨Y,hY⟩ := hu.2.2.2.1
  obtain ⟨C,hC,hb⟩ := hY.2.2.2 0 1 0 0
  have ht : Shear.Poly (stretch M) := (a_poly (frame hm.1)).mul Shear.Poly.space
  apply dominated ((Shear.Poly.const C).mul ((Shear.Poly.const 1).add (ht.pow 2)))
  filter_upwards [Band.tend.eventually hb,fit (frame hm.1),Band.pos,pull_diff hd hD hm hu]
    with q hh hf hp hd'
  have hx : M.γ q.p.2 ∈ d₁.surface := hD.1 (hm.2.2.2.1 ▸ mem_range_self _)
  have hi := hh _ hx _ hf
  have hk : |logD 1 (fun t => pull M d₁ U t q.p) q.h| ≤ C*q.h*(1+stretch M q^2) := by
    simpa only [covNorm,cov,iteratedDeriv_zero,Finset.univ_unique,Finset.sum_singleton,
      Real.sqrt_sq_eq_abs,jetError,Nat.zero_add,Finset.sum_range_one,pow_zero,pow_one,one_mul,
      logD,iteratedDeriv_one,deriv_sub_const,pull,stretch,Real.sq_sqrt
        (show 0 ≤ 1+(M.a q.p.2*q.p.1)^2 by positivity)] using hi
  rw [RefBuild.log_one hd',abs_mul,abs_of_pos hp] at hk
  apply le_of_mul_le_mul_left _ hp
  exact hk.trans_eq (by ring)

lemma summed_rate (hd : Geometry d₁) (hD : Label d₁ D) (hm : PlaneModel v d₁ D M)
    (hu : Reference v d₁ d₁.surface U) (hs : Summed v M d₁ d₁.surface U (fun x _ => M.γ x)) :
    Shear.Poly (obs (dot (pot M))) := by
  obtain ⟨C,hC,hb⟩ := hs.2 0 1 1 one_pos
  have hh : Shear.Poly (fun q => obs (dot (pot M)) q - obs (dot (pull M d₁ U)) q) := by
    apply dominated (Shear.Poly.const C)
    filter_upwards [Band.tend.eventually hb,Band.pos,differentiable hm.1,pull_diff hd hD hm hu]
      with q hh hp hm' hd'
    have hk : |logD 1 (fun t => pot M t q.p - pull M d₁ U t q.p) q.h| ≤ C*q.h := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Real.rpow_one,pull,pot,mul_assoc]
        using hh _ q.inside q.p.2 0
    change |logD 1 ((fun t => pot M t q.p) - (fun t => pull M d₁ U t q.p)) q.h| ≤ C*q.h at hk
    rw [RefBuild.log_one (hm'.sub hd'),(hm'.hasDerivAt.sub hd'.hasDerivAt).deriv,
      abs_mul,abs_of_pos hp,mul_comm C] at hk
    exact le_of_mul_le_mul_left hk hp
  exact poly_eq (hh.add (pull_rate hd hD hm hu))
    (Eventually.of_forall fun _ => sub_add_cancel _ _)

def difference (v : Normal) (M : Cylinder) (t : ℝ) (p : Plane) :=
  fV M t p - 2*v.lower p.1

lemma difference_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) : Tame (difference v M) := by
  have hall : Label d₁ d₁.surface := ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩
  obtain ⟨U,hu⟩ := RefBuild.single_reference hv hd hall
  have hs := hm.2.2.2.2.2 _ hall hD.1 U hu
  have he (p : Plane) (t : ℝ) : difference v M t p =
      M.a p.2^2 * pot M t p - 2*v.lower p.1 := by
    simp [difference,fV,valB,Cylinder.b,hm.2.1]
  have ht : ∀ᶠ q in Band.limit, HasDerivAt (fun t => difference v M t q.p)
      (M.a q.p.2^2 * obs (dot (pot M)) q) q.h := by
    filter_upwards [differentiable hm.1] with q hq
    simp_rw [he]
    exact (hq.hasDerivAt.const_mul _).sub_const _
  exact ⟨(potential_lin hv hd hD hm).poly,
    poly_eq (((a_poly (frame hm.1)).pow 2).mul (summed_rate hd hD hm hu hs))
      (ht.mono fun _ h => h.deriv.symm),ht.mono fun _ h => h.differentiableAt⟩


end Corner.FormSpeed

module
public import Resonant.Smooth.Neumann
public import Resonant.Folds.Resolver

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}


lemma S_half (P : Base N) (z : X P) (hf : ∀ x ∈ P.d.closed, Half x f)
    (hfe : ∀ x : P.d.closed, f x = z x) :
    ∃ g, ClassicalField P.d g ∧ (∀ x : P.d.closed, g x = S P z x) ∧
      (∀ x : P.d.closed, g x - Lap g x = z x) ∧ ∀ x ∈ P.d.closed, LocalC2H P.d.Ω x g := by
  let c := ‖z‖ + 1
  let b := fun x => smoothRep z x + c
  have hc (x) (hx : x ∈ P.d.closed) : 0 < b x := by
    have h : ‖smoothRep z x‖ ≤ ‖z‖ :=
      ((S P z).norm_coe_le_norm ⟨x,hx⟩).trans (S_bound z)
    rw [Real.norm_eq_abs,abs_le] at h
    unfold b c; linarith
  let V := fun x => (smoothRep z x - f x) / b x
  have hV (x) (hx : x ∈ P.d.closed) : Half x V := by
    have hu : Half x (smoothRep z) := Half.of_c1 (rep_smooth z).contDiffAt
    exact (hu.sub (hf x hx)).div (hu.add (Half.const c)) (hc x hx).ne'
  have hv : ContinuousOn V P.d.closed := fun x hx => (hV x hx).continuous.continuousWithinAt
  obtain ⟨C,hC⟩ := P.ok.compact.exists_bound_of_continuousOn hv
  have hb : ∃ C, ∀ x ∈ P.d.Ω, ‖V x‖ ≤ C := ⟨C,fun x hx => hC x (subset_closure hx)⟩
  obtain ⟨w,hw,hw'⟩ := const_rep P.ok c
  have he : ⇑(J P.ok (soh P z+w)) =ᵐ[volume.restrict P.d.Ω] b := by
    rw [map_add]
    exact (Lp.coeFn_add ..).trans ((rep_ae z).add (val hw))
  have he' : ∀ᵐ x ∂volume.restrict P.d.Ω,
      V x * J P.ok (soh P z+w) x = J P.ok (soh P z) x - extn z x := by
    filter_upwards [ae_restrict_mem P.ok.isOpen.measurableSet,he,rep_ae z] with x hx h₁ h₂
    rw [h₁,h₂,extn_eq z (subset_closure hx),← hfe]
    exact div_mul_cancel₀ _ (hc x (subset_closure hx)).ne'
  have heq := ((weak z).offset hw').linear (laplace_bounds (hv.mono subset_closure) hb) he'
  obtain ⟨g,hg,hr,hp,ht⟩ := neumann_half P.ok _ hV hb heq
  have hg' := eq_closed P.ok (classical_cont hg) ((rep_smooth z).continuous.continuousOn.add
    (continuousOn_const (c := c))) ((val hr).symm.trans he)
  have hk := const_classical P.d c
  let u : Field N := g - (fun _ => c)
  have hu : ClassicalField P.d u := sub_classical hg hk
  refine ⟨u,hu,?_,?_,fun x hx => (ht x hx).sub_const c⟩
  · intro x
    change g x - c = smoothRep z x
    rw [show g x = smoothRep z x + c from hg' x.2,add_sub_cancel_right]
  · have h : Same P.d (u - Lap u) f := by
      refine eq_closed P.ok ((classical_cont hu).sub (lap_cont hu.1))
        (fun x hx => (hf x hx).continuous.continuousWithinAt) ?_
      filter_upwards [ae_restrict_mem P.ok.isOpen.measurableSet] with x hx
      have hh := subset_closure hx
      have h₁ : g x = b x := hg' hh
      have h₂ : Lap u x = smoothRep z x - f x := by
        rw [show Lap u x = Lap g x by
          rw [Lap,Lap,show u = g - (fun _ => c) from rfl,(hg.1 _ hh).laplacian_sub (hk.1 x hh),
            InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero],
          hp x hx,h₁]
        exact div_mul_cancel₀ _ (hc x hh).ne'
      rw [Pi.sub_apply,h₂]
      change g x - c - _ = _
      rw [h₁,show b x = smoothRep z x + c from rfl]
      ring
    exact fun x => (h x.2).trans (hfe x)

end Corner.Up


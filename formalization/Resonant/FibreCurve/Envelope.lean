module
public import Resonant.FibreCurve.Model
public import Resonant.Envelope.Correct
public import Resonant.Shear.Matrix
public import Resonant.Shear.Entries
public import Resonant.Ripple.Plane
public import Resonant.Doublet.Band
public import Resonant.Doublet.Comparison

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.Envelope.Correct
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}

theorem axial_plane {d : Data 2} {D : Set (E 2)} (hv : Calibrated v) (hd : Geometry d)
    (hD : Label d D) (hm : AxialPlaneModel v d D M) :
    ∃ U V, Corrections v M U V := corrections hv hm.1 (axial_first_symbol hv hd hD hm)
end Corner.Envelope

-- Fibre-weighted version of Resonant.Shear.Matrix
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}
variable {d₀ : Data 2} {D : Set (Corner.E 2)}

lemma axial_matrix_lin (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D)
    (hm : AxialPlaneModel v d₀ D M) (i j : Axis) :
    Lin (fun q => change v M q i j) 0 (fun q => leading M q.p i j) := by
  have H := frame hm.1
  have h₁ := ((normal_lin H i).mul (normal_lin H j)).sub
    (Lin.const (Strip.normal i * Strip.normal j))
  have h₂ := (((tangent_lin H).mul (angular_lin H hm.2.1 i)).mul (angular_lin H hm.2.1 j)).sub
    (Lin.const (M.ρ^2 * Strip.tangent i * Strip.tangent j))
  have h₃ := ((axial_potential_lin hv hd hD hm).mul (Lin.const (val i))).mul (Lin.const (val j))
  refine ((h₁.add h₂).add h₃).congr (Eventually.of_forall fun q => ?_) (by ring) ?_
  · simp only [Band.change,zz_eq H hm.2.1,outer]
    ring
  intro q
  rw [← kinetic]
  ring
end Corner.Shear

-- Fibre-weighted version of Resonant.Shear.Entries
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}

theorem axial_entries {d₀ : Data 2} {D : Set (Corner.E 2)}
    (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D) (hm : AxialPlaneModel v d₀ D M)
    (hs : S.L.potential = v.lower) (i j : Axis) : Expansion S M i j := by
  obtain ⟨hl,e,he,hu⟩ := axial_matrix_lin hv hd hD hm i j
  have hc := Poly.bdd (Band.cutoff (frame hm.1))
  refine ⟨Poly.global (F := fun p => leading M p i j) hl,local_error ?_ ?_,local_error ?_ ?_⟩
  · refine ⟨_,hc.mul (hl.add (Poly.time.mul he)),?_⟩
    filter_upwards [Band.pos,hu] with q hx hy
    rw [restore hs M q i j hx,hy]
    ring
  · filter_upwards [valid hm.1] with _ ha _ hp
    exact outside ha S hp i j
  · refine ⟨_,hc.mul he,?_⟩
    filter_upwards [Band.pos,hu] with q hx hy
    rw [restore hs M q i j hx,hy]
    ring
  filter_upwards [valid hm.1] with h ha p hp
  rw [outside ha S hp i j,ha.off (le_of_not_ge hp),mul_zero,zero_mul,sub_zero]
end Corner.Shear

-- Fibre-weighted version of Resonant.Ripple.Plane
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}
variable {q : Window v M} {U V : ℝ → Line} {m : ℕ}
open Envelope
variable {A₀ B₀ : Window v M → Wave}
variable {d₀ : Data 2} {D : Set (Corner.E 2)}

theorem axial_plane_uniform (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D)
    (hm : AxialPlaneModel v d₀ D M) (hs : S.L.potential = v.lower) :
    Duo.Uniform v M S :=
  uniform hv hm.1 hs (axial_first_symbol hv hd hD hm) (Shear.axial_entries hv hd hD hm hs)
end Corner.Ripple

-- Fibre-weighted version of Resonant.Doublet.Band
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}
open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}
variable {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U V : ℝ → Line}
namespace BandAt
variable (H : BandAt v M S L c C h)
include H
end BandAt

theorem axial_bands (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (hl : Enumerates v M L) (hs : S.L.potential = v.lower) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), BandAt v M S L c C h := by
  have hb := Band.axial_plane hv hd hD hm
  obtain ⟨c,hc,C,hC,hf⟩ := fine hv hm.1 hm.2.1 hl hb hs
    ((Ripple.axial_plane_uniform hv hd hD hm hs).quasi hv.2.2.2.2.1)
  obtain ⟨D,hD',he⟩ := Rungs.small hm.1 (hb.small hv hm.1 hs)
  have ht : Tendsto (fun h => D*Trial.rate h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using Trial.small.const_mul D
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hg := hh.mul_const (speed v M)
  rw [zero_mul] at hg
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hf,he,ht.eventually (ge_mem_nhds (half_pos one_pos)),
    hh.eventually (ge_mem_nhds zero_lt_one),hg.eventually (ge_mem_nhds zero_lt_one)]
    with h ha hx hd' hl' hg'
  have H : Arc S M h (D*Trial.rate h) := ⟨ha.valid,hx,hd'⟩
  refine ⟨ha,hs,fun u => ?_,hl',hg'⟩
  have hm' := H.controls (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) u 0
  rw [Rungs.endpoint] at hm'
  exact hm'
end Corner.Doublet

-- Fibre-weighted version of Resonant.Doublet.Comparison
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}
open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}
variable {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U V : ℝ → Line}
variable {p₁ : Ripple.Window v M} {i₀ j₀ : Axis}

theorem axial_comparison (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (hs : S.L.potential = v.lower)
    (L : Levels) (c C : ℝ) (hp : 0 < c) :
    ∃ d > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ H : BandAt v M S L c C h,
      ∀ n, ∀ hn : NearEnergy v M L c h n 0, ∀ σ f, ∀ hf : CMode v M h 0 (L h n 0 σ) f,
        ∃ X, Accurate (H.point hn) (Meridian.lift S hf.1) X d := by
  obtain ⟨U,V,hc⟩ := Envelope.axial_plane hv hd hD hm
  obtain ⟨A,hA,ha⟩ := leading_error hv hm.1 hc
  obtain ⟨B,hB,hb⟩ := proximity hv hm.1 hc (Envelope.axial_first_symbol hv hd hD hm)
    (Shear.axial_entries hv hd hD hm hs) L c C hp
  have h₁ := constant_pos hm.1
  have h₂ := Flux.base_pos
  refine ⟨constant M * B + 8*A*Flux.baseSize,by positivity,?_⟩
  filter_upwards [hb] with h hh H n hn σ f hf
  exact compare hv hm.1 hc.beta (Ripple.wave_ok hv hm.1 hc _) hf.1 (H.point hn)
    (ha _) (hh H n hn σ f hf)
end Corner.Doublet

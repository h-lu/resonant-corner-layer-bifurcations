module
public import Resonant.PairContour.Scalar

@[expose] public noncomputable section
namespace Corner.PairContour
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}

open Variation
open scoped Real
attribute [local instance] Measure.Subtype.measureSpace
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

lemma integralAt {G : E × ℝ → F} (hg : ∀ y ∈ angles, ContDiffAt ℝ ∞ G (x,y)) :
    ContDiffAt ℝ ∞ (fun u => ∫ y in angles, G (u,y)) x := by
  apply contDiffAt_infty.mpr
  intro k
  let W := {z | ContDiffAt ℝ k G z}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ k G z from hz).eventually (by simp)
  have hsub : ({x} : Set E) ×ˢ angles ⊆ W := by
    rintro ⟨_,_⟩ ⟨rfl,hy⟩
    exact (hg _ hy).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨I,D,hi,_,ht,hD,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  have hi' : Integrable (fun _ : Icc (0:ℝ) (2*π) => (1:ℝ)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      (show IntegrableOn (fun _ : ℝ => (1:ℝ)) angles volume from continuous_const.integrableOn_Icc)
  have hg' : ContDiffOn ℝ k G W := fun z hz =>
    (show ContDiffAt ℝ k G z from hz).contDiffWithinAt
  have hm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := k) (U := I) hi'
    continuous_subtype_val ho hg' (fun _ hx z => h ⟨hx,hD z.2⟩)
  apply ContDiffOn.contDiffAt (s := I) _ (hi.mem_nhds (ht rfl))
  apply hm.congr
  intro y _
  rw [← integral_subtype measurableSet_Icc]
  simp only [one_smul]

def sector (T : Op S) (a r : ℝ) (u : graph S.A) (θ : ℝ) :=
  (-point r θ) • (form T ((a:ℂ) + point r θ)).inverse (Meridian.base S u)

def select (T : Op S) (a r : ℝ) (u : graph S.A) :=
  ((2*π:ℂ)⁻¹) • ∫ θ in angles, sector T a r u θ

variable {D : E → Op S} {d e w : E → ℝ} {U : E → graph S.A}

lemma smulAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] {b : E → ℂ} (hb : ContDiffAt ℝ ∞ b x) (y : X) :
    ContDiffAt ℝ ∞ (fun p => b p • y) x := hb.smul contDiffAt_const

lemma invAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] {A : E → X →L[ℂ] X}
    (h : ContDiffAt ℝ ∞ A x) (hi : (A x).IsInvertible) :
    ContDiffAt ℝ ∞ (fun p => (A p).inverse) x :=
  ((hi.contDiffAt_map_inverse (n := ∞)).restrict_scalars ℝ).comp x h

lemma sectorAt (hD : ContDiffAt ℝ ∞ D x) (hd : ContDiffAt ℝ ∞ d x)
    (he : ContDiffAt ℝ ∞ e x) (hU : ContDiffAt ℝ ∞ U x) (hw : ContDiffAt ℝ ∞ w x)
    (hi : (form (D x) ((d x:ℂ) + point (e x) (w x))).IsInvertible) :
    ContDiffAt ℝ ∞ (fun p => sector (D p) (d p) (e p) (U p) (w p)) x := by
  have hp : ContDiffAt ℝ ∞ (fun p => point (e p) (w p)) x := by
    unfold point circleMap
    exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp x he).mul
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp x hw).mul contDiffAt_const).cexp))
  have hz : ContDiffAt ℝ ∞ (fun p => form (D p) ((d p:ℂ) + point (e p) (w p))) x :=
    hD.sub (smulAt ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hd).add hp) (Meridian.base S))
  have hb := ((Meridian.base S).restrictScalars ℝ).contDiff.contDiffAt.comp x hU
  have hinv : ContDiffAt ℝ ∞ (fun p => (form (D p) ((d p:ℂ) + point (e p) (w p))).inverse) x :=
    invAt hz hi
  exact hp.neg.smul (Orbit.smooth_apply_at hinv hb)

lemma selectAt (hD : ContDiffAt ℝ ∞ D x) (hd : ContDiffAt ℝ ∞ d x)
    (he : ContDiffAt ℝ ∞ e x) (hU : ContDiffAt ℝ ∞ U x)
    (hi : ∀ θ, (form (D x) ((d x:ℂ) + point (e x) θ)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun p => select (D p) (d p) (e p) (U p)) x := by
  apply ContDiffAt.const_smul
  apply integralAt (G := fun p : E × ℝ => sector (D p.1) (d p.1) (e p.1) (U p.1) p.2)
  intro θ _
  exact sectorAt (hD.comp _ contDiffAt_fst) (hd.comp _ contDiffAt_fst)
    (he.comp _ contDiffAt_fst) (hU.comp _ contDiffAt_fst) contDiffAt_snd (hi θ)
end

lemma integrable (ho : Off R a r) (hr : 0 < r) (u : graph S.A) :
    IntegrableOn (sector P.T a r u) angles := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro θ _
  exact (sectorAt contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
    contDiffAt_id (ho.inv hr θ)).continuousAt.continuousWithinAt

end Corner.PairContour

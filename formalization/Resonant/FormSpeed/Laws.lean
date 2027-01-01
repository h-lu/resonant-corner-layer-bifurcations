module
public import Resonant.FormSpeed.Mode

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


lemma common (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (hl : Enumerates v M L) (hs : S.L.potential = v.lower) :
    ∃ c > 0, ∃ C > 0, ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      BandAt v M S L c C h ∧ FormBound v M L c A h := by
  obtain ⟨c,hc,C,hC,h⟩ := bands hv hd hD hm hl hs
  obtain ⟨A,hA,h₁⟩ := fixed hv hd hD hm hs L c C hc
  exact ⟨c,hc,C,hC,A,hA,(h.and h₁).mono fun _ h => ⟨h.1,h.2 h.1⟩⟩

lemma lift_law (h₁ : LevelLaw v M L c C h) (h₂ : C ≤ a) :
    LevelLaw v M L c a h :=
  ⟨h₁.1,h₁.2.1,fun n m hn σ => (h₁.2.2 n m hn σ).trans
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))⟩

lemma lift_form (h₁ : FormBound v M L c C h) (h₂ : C ≤ a) (hh : 0 < h) :
    FormBound v M L c a h := by
  intro n m hn σ f hf
  exact (h₁ n m hn σ f hf).trans (mul_le_mul_of_nonneg_right h₂ (by split <;> positivity))

def Laws (v : Normal) (M : Cylinder) (L : Levels) (c C ε : ℝ) :=
  (∀ n m s, LocallyLipschitzOn (Ioo 0 ε) (fun h => L h n m s)) ∧
  (∀ h ∈ Ioo 0 ε, LevelLaw v M L c C h) ∧
  ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m, NearEnergy v M L c h n m →
    ∀ s, WaveSpeed M L h C n m s

lemma together (hv : Calibrated v) (hh : ∀ h ∈ Ioo 0 ε, LevelLaw v M L c C h ∧ FormBound v M L c C h)
    (hr : ∀ h ∈ Ioo 0 ε, OpTime.Regular M h) :
    Laws v M L c C ε := by
  have H : OpTime.Interval v M L ε := ⟨hr,fun _ ht => (hh _ ht).1.1⟩
  exact ⟨H.lip hv,fun _ ht => (hh _ ht).1,Motion.rates hv H (fun _ ht => (hh _ ht).2)⟩

theorem plane (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (hl : Enumerates v M L) :
    ∃ c > 0, ∃ C > 0, ∃ ε > 0, Laws v M L c C ε := by
  obtain ⟨S,hs⟩ := Meridian.scale hv.lower
  obtain ⟨c,hc,C,hC,A,hA,h⟩ := common hv hd hD hm hl hs
  obtain ⟨ε,hε,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and (OpTime.regular hm.1))
  refine ⟨c,hc,max C A,hC.trans_le (le_max_left _ _),ε,hε,together hv ?_ (fun _ hx => (hi hx).2)⟩
  intro t ht
  obtain ⟨⟨hb,hg⟩,_⟩ := hi ht
  exact ⟨lift_law (hb.toFine.law hv) (le_max_left _ _),lift_form hg (le_max_right _ _) ht.1⟩


end Corner.FormSpeed

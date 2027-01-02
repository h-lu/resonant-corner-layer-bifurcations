module
public import Resonant.OrbitJet.Section
public import Resonant.Optic.Result

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}
variable {K : ℝ} {W : Coeff (k+1+j)}
open Rotation (section_eq)
open Away
open Locality (FlatOnSet)

def problem (d : Data (k+1)) (j : ℕ) (V : Family (k+1)) :=
  ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ p, Rotation.solves d j h p ∧
    ∀ a ∈ d.closed, |p a - V h a| ≤ h^K

def baseProblem (v : Normal) (d : Data (k+1)) (j : ℕ) :=
  ∀ r, Geometry (rotated d j r) → ∀ D, Label d D → D.Nonempty →
    ∀ U, Reference v (rotated d j r) (quotient (k+1) j ⁻¹' D) U →
      problem d j (sectionValue k j U)

lemma approx (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j)
    (ha : Geometry (rotated d j r)) (hD : Label d D)
    (hu : Reference v (rotated d j r) (quotient (k+1) j ⁻¹' D) U)
    (he : problem d j (sectionValue k j U)) : Rotary.Approx d j r U := by
  intro K
  filter_upwards [he (K+1),fibre hv hd hp hj ha hD hu (K+1),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with h ⟨p,hp',ht⟩ hf hh
  apply Rotary.of_quotient hd hp hp'
  intro x hx
  have hm : quotient (k+1) j x ∈ d.closed := by rwa [Rotation.closed hp] at hx
  have hs := section_eq (Rotation.pole_norm j) (hp _ hm).le
  have hv := hf x hx _ hs.symm
  rw [abs_sub_comm] at hv
  refine (abs_sub_le _ (sectionValue k j U h (quotient (k+1) j x)) _).trans
    ((add_le_add (ht _ hm) hv).trans ?_)
  rw [Real.rpow_add_one hh.1.ne']
  nlinarith [mul_le_mul_of_nonneg_left hh.2.le (Real.rpow_nonneg hh.1.le K)]

theorem lifted (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j)
    (he : baseProblem v d j) : Lifted v d j := by
  apply Rotary.lifted hv hd hp hj
  · intro r ha
    exact Rotary.index_of_comparison fun D hD _ U hu W hw =>
      lowComparison v hv _ ha D hD U hu W hw
  exact fun r ha D hD hn U hu => approx hv hd hp hj ha hD hu (he r ha D hD hn U hu)

def defect (d : Data (k+1)) (j : ℕ) (V : Family (k+1)) : Family (k+1) :=
  fun h a => (-(h^3)*Rotation.weighted j (V h) a + (V h a - d.p a)^2 - (d.q a)^2) / h^2

theorem initial (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j)
    (ha : Geometry (rotated d j r)) (hD : Label d D)
    (hu : Reference v (rotated d j r) (quotient (k+1) j ⁻¹' D) U) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), ClassicalField d (sectionValue k j U h) ∧
      Smooth d.closed (sectionValue k j U h)) ∧
    ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a ∈ d.closed,
      |defect d j (sectionValue k j U) h a| ≤ h^K := by
  have hf := Zoom.smoothN hu.1
  refine ⟨hf.mono (fun _ h => ⟨sect_field hd hp h.1,
    fun a ha => (h.2 _ (enters hp ha j r)).comp a (ray (k := k)
      (Rotation.pole j)).contDiff.contDiffAt⟩),fun K => ?_⟩
  let S : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩
  filter_upwards [hf,Retract.residual_flat hv hd hp hj ha hD hu S K] with h hi hs a ha'
  let x := ray (Rotation.pole j) a
  have he : quotient (k+1) j x = a := section_eq (Rotation.pole_norm j) (hp _ ha').le
  have hb : 0 < tau (quotient (k+1) j x) := he.symm ▸ hp _ ha'
  have hc := (sect_field hd hp hi.1).1 _ (show quotient (k+1) j x ∈ d.closed by rwa [he])
  have hl := Rotation.lap hb hc
  rw [he] at hl
  specialize hs x (enters hp ha' j r)
  change |residual (rotated d j r) (retract U (sectionMap k j)) h x| ≤ h^K at hs
  have ht : retract U (sectionMap k j) h = (U h ∘ ray (Rotation.pole j)) ∘ quotient (k+1) j := rfl
  rw [residual,F,ht,hl] at hs
  simpa only [rotated,Function.comp_apply,he] using! hs

end Corner.OrbitJet

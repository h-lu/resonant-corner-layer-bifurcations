module
public import Resonant.Concentration.Exclude
public import Resonant.Crossing.Windows
public import Resonant.Counting.Population

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}
open Outside Virial RefBuild
variable {T : Collar d} {v : Normal} {D : Set (E N)}
open Zoom Flatten
variable {ι : Type} {𝓕 : Ultrafilter ι} {b₀ X : ι → E N}
    {H eig : ι → ℝ} {ψ : ι → Field N} {w₀ : E N}

theorem positive (hd : Geometry d) (hv : Calibrated v)
    (hD : Label d D) (hu : Reference v d D U) :
    Crossing.Positive d U := by
  unfold Crossing.Positive
  by_contra! hf
  let ε (n : ℕ) := ((n:ℝ)+1)⁻¹
  have bad (n : ℕ) :
      ∃ h ∈ Ioo (0:ℝ) (ε n), ∃ a, |a| ≤ ε n ∧
        ∃ φ, Mode d h (U h) a φ ∧ speedForm d U h φ < ε n := by
    have hn : 0 < ε n := by unfold ε; positivity
    obtain ⟨h,he,hh⟩ := ((hf _ hn).and_eventually (Ioo_mem_nhdsGT hn)).exists
    exact ⟨h,hh,he⟩
  choose H hH eig he ψ hm hs using bad
  let 𝓕 := Ultrafilter.of (atTop : Filter ℕ)
  have hε : Tendsto ε 𝓕 (𝓝 0) := (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have hh : Tendsto H 𝓕 (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun i => (hH i).1.le) (fun i => (hH i).2.le) hε,
      Eventually.of_forall fun i => (hH i).1⟩
  have ht : Tendsto eig 𝓕 (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => by
      simpa [Real.norm_eq_abs] using he i) hε
  obtain ⟨T⟩ := collar hd
  have hm' := Eventually.of_forall (f := (𝓕 : Filter ℕ)) hm
  exact exclude hd hv hD hu hh ht hm' (zero_energy hd T hu hh ht hm' hε
    (Eventually.of_forall fun i => (hs i).le))

theorem windows (hd : Geometry d) (hv : Calibrated v)
    (hD : Label d D) (hu : Reference v d D U) : Away.WindowBound d U :=
  Crossing.windows hd hu.1 (positive hd hv hD hu) (population hd hu.1 hu.2.2.1)

end Corner.Concentration

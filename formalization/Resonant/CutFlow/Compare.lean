module
public import Resonant.ModeRank.Choice
public import Resonant.OffCount.Compare
public import Resonant.BandTransfer.Density

@[expose] public noncomputable section
namespace Corner.CutFlow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Crossing
open ModeRank (Cut ListAt amount)
open BandTransfer (density_pos)
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U Y : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {S : Fin r → Levels} {F : Fin r → Traveling}
  {a b c h t K L ρ ε δ : ℝ} {I J : Set ℝ} {q : X B}
  {A : Cluster.Spectrum β U h} {A' : Cluster.Spectrum β Y t}

open OffCount (upper lower form reverse)

lemma compare_families (E : Transport β h A.base t A'.base q ρ) (hr : 0 < ρ)
    (hI : ∀ i, A.val i ∈ I → A.val i ≤ a) (hJ : ∀ i, A'.val i ∉ J → b ≤ A'.val i)
    (hgap : ρ * (a + ‖q‖) < b) (G : Band A I n) (G' : Band A' J m) :
    n ≤ m := by
  let L := (get β m G'.put).toLinearMap.comp G.put.toLinearMap
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro x hz
    by_contra hx
    have hp := β.mass_pos (u := G.put x) (by
      intro h
      exact hx (G.ortho.inj (h.trans (map_zero _).symm)))
    have he := lower hJ G' ((E _ _).mp (G.invariant x)) hz
    rw [map_smul,smul_apply,smul_eq_mul,map_add,
      add_apply] at he
    have hh := he.trans (mul_le_mul_of_nonneg_left (add_le_add (upper hI G x)
      (form q (G.put x))) hr.le)
    rw [← add_mul,← mul_assoc] at hh
    exact (mul_lt_mul_of_pos_right hgap hp).not_ge hh
  simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective hi



def count (β : Weight B) (U : Family N) (h a : ℝ) :=
  if h' : ∃ n, WCount B.d U β.field (density N) h (Iio a) n then h'.choose else 0

lemma counted (hc : WCount B.d U β.field (density N) h (Iio a) n) :
    count β U h a = n := by
  have he := Exists.intro (p := fun k => WCount B.d U β.field (density N) h (Iio a) k) n hc
  rw [count,dite_eq_left he]
  exact he.choose_spec.unique hc

lemma counted_at (A : Cluster.Spectrum β U h) (a : ℝ) :
    count β U h a = (A.val ⁻¹' Iio a).ncard :=
  counted (A.count bddAbove_Iio (density_pos _ A.setup.pos))

lemma sublevel (A : Cluster.Spectrum β U h) (a : ℝ) :
    Nonempty (Band A (Iio a) (count β U h a)) := by
  rw [counted_at A]
  exact band A bddAbove_Iio

end Corner.CutFlow

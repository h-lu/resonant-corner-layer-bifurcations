module
public import Resonant.SlowField.Sample

@[expose] public noncomputable section
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (Block)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : Block v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

def scale (h : ℝ) (i j : Axis) := wt h i * wt h j

lemma wt_le (hh : h ∈ Ioc (0:ℝ) 1) (i : Axis) : wt h i ∈ Icc h 1 := by
  fin_cases i
  · exact ⟨hh.2,le_rfl⟩
  · exact ⟨hh.2,le_rfl⟩
  exact ⟨le_rfl,hh.2⟩

lemma scale_bound (hh : h ∈ Ioc (0:ℝ) 1) (i j : Axis) : scale h i j ∈ Icc (h^2) 1 := by
  rw [sq]
  exact ⟨mul_le_mul (wt_le hh i).1 (wt_le hh j).1 hh.1.le (Shear.wt_pos hh.1 i).le,
    (mul_le_of_le_one_left (Shear.wt_pos hh.1 j).le (wt_le hh i).2).trans (wt_le hh j).2⟩

lemma scale_pos (hh : 0 < h) (i j : Axis) : 0 < scale h i j :=
  mul_pos (Shear.wt_pos hh i) (Shear.wt_pos hh j)

def approx (B : Block v P) (i j : Axis) (A : ℕ → Profile) (n : ℕ) (ρ h z x : ℝ) :=
  scale h i j * (switch (B.Y ρ) h z * (h * partialSum A n ρ h z x))

lemma approx_reg (hA : ∀ l, ShapePeel.Symbolic (interior B.K) (A l)) (hr : ρ ∈ interior B.K)
    (i j : Axis) (n : ℕ) (h z : ℝ) : ContDiff ℝ ∞ (approx B i j A n ρ h z) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_const.mul (smooth hA hr _ _)))

lemma approx_bound (hA : ∀ l, ShapePeel.Symbolic (interior B.K) (A l))
    (hr : ρ ∈ interior B.K) (i j : Axis) (k n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z x,
      |iteratedDeriv k (approx B i j A n ρ h z) x| ≤ scale h i j * tenth h^9 / 2 := by
  filter_upwards [partial_bound hA isOpen_interior hr k n (by norm_num : (0:ℝ)<1/2),
    Strip.valid (B.torus (interior_subset hr)).1] with h hp hd z x
  have hv := hd.hp
  have hs := scale_pos hd.hp i j
  have hh := root_pos hd.hp
  obtain ⟨hw,hw'⟩ := hd.sw z
  unfold approx
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,
    abs_mul,abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg hw,abs_of_pos hd.hp]
  by_cases hz : |z| ≤ 2*Rlog h
  · refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hw') hs.le).trans ?_
    have he : h = tenth h^9 * tenth h := by rw [← pow_succ,root_power hd.hp.le]
    calc
      _ = scale h i j * tenth h^9 *
          (tenth h * |iteratedDeriv k (partialSum A n ρ h z) x|) := by
            nth_rw 2 [he]
            ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp _ hz x) (by positivity)).trans_eq (by ring)
  rw [hd.off (le_of_not_ge hz),zero_mul,mul_zero]
  positivity

end Corner.SlowField

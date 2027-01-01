module
public import Resonant.SlowField.Interpolation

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

lemma delta_eq {F : Strip.Field} (hf : Slab h F) (k : ℕ) (z x : ℝ) :
    delta k F (z,x) = iteratedDeriv k (fun t => F (z,t)) x := by
  induction k generalizing x with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [SlowEnergy.delta_eq,iteratedDeriv_succ]
    change fderiv ℝ (delta k F) (z,x) (0,1) = _
    rw [← GroundForm.alongX_eq (SlowEnergy.slab hf k),GroundForm.alongX]
    simp only [ih]

lemma along (H : ShapePeel.Expansion B Z) (hr : ρ ∈ interior B.K)
    (hs : S.L.potential = v.lower) (i j : Axis) (R : Regime ι) (z x : ι → ℝ) (k : ℕ) :
    ∀ᶠ p in R.l, |delta k (Strip.correction S (B.Y ρ) (R.h p) i j) (z p,x p)| ≤
      GroundForm.scale (R.h p) (tenth (R.h p)^9) i j := by
  obtain ⟨n,hn⟩ := remainder_bound H hr hs i j R z x k
  filter_upwards [hn,R.down.eventually (approx_bound (H.reg i j) hr i j k n),
    R.down.eventually (Strip.valid (B.torus (interior_subset hr)).1)] with p hp ha hd
  have hu : ContDiff ℝ ∞ (field B S i j ρ (R.h p) (z p)) :=
    (hd.corrected S i j).smooth.comp (contDiff_const.prodMk contDiff_id)
  have ht := approx_reg (H.reg i j) hr i j n (R.h p) (z p)
  rw [error,iteratedDeriv_sub (hu.contDiffAt.of_le (by simp))
    (ht.contDiffAt.of_le (by simp))] at hp
  rw [delta_eq (hd.corrected S i j)]
  have hb := ha (z p) (x p)
  have he := add_le_add hp hb
  rw [add_halves] at he
  have hh := (abs_sub_le (iteratedDeriv k (field B S i j ρ (R.h p) (z p)) (x p))
    (iteratedDeriv k (approx B i j (Z i j) n ρ (R.h p) (z p)) (x p)) (0:ℝ))
  rw [sub_zero,sub_zero] at hh
  replace hh := hh.trans he
  exact hh.trans_eq (by unfold scale GroundForm.scale; ring)

def regime : Regime (ℝ × Plane) :=
  ⟨comap Prod.fst (𝓝[>] 0),Prod.fst,tendsto_comap⟩

lemma component (hr : ρ ∈ interior B.K) (hs : S.L.potential = v.lower)
    (i j : Axis) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p,
      |delta k (Strip.correction S (B.Y ρ) h i j) p| ≤
      GroundForm.scale h (tenth h^9) i j := by
  obtain ⟨_,H⟩ := ShapePeel.expand B
  have he := along H hr hs i j regime (fun p => p.2.1) (fun p => p.2.2) k
  filter_upwards [eventually_comap.mp he] with h hh p
  exact hh (h,p) rfl

end Corner.SlowField

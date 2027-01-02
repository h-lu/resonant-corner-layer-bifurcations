module
public import Resonant.Rotary.Empty

@[expose] public noncomputable section
namespace Corner.Rotary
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

def At (d : Data (k+1)) (j : ℕ) (r : ℝ) (U : Family (k+1+j)) (h K : ℝ) :=
  ∃ u, Solves (rotated d j r) h u ∧ SupLE (rotated d j r) (u - U h) (h^K) ∧ Fixed d j r u

def Approx (d : Data (k+1)) (j : ℕ) (r : ℝ) (U : Family (k+1+j)) :=
  ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), At d j r U h K

def Trial (d : Data (k+1)) (j : ℕ) (r : ℝ) (U : Family (k+1+j)) (h : ℝ) (n : ℕ) :=
  0 < h ∧ n*h < 1 ∧ At d j r U h n

lemma trial (H : Approx d j r U) (n : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), Trial d j r U h n := by
  have hn := Azimuth.small.const_mul (n:ℝ)
  rw [mul_zero] at hn
  exact eventually_mem_nhdsWithin.and ((hn.eventually (gt_mem_nhds one_pos)).and (H n))

lemma last (hh : Trial d j r U h 0) :
    ∃ n, Trial d j r U h n ∧ ∀ i, Trial d j r U h i → i ≤ n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/h)
  have ht : {n | Trial d j r U h n}.Finite := by
    refine (finite_Iio m).subset fun n hn => ?_
    have h' := (lt_div_iff₀ hh.1).mpr (show (n:ℝ)*h < 1 from hn.2.1)
    exact_mod_cast h'.trans hm
  obtain ⟨n,hn,he⟩ := ht.exists_maximal ⟨0,hh⟩
  exact ⟨n,hn,fun i hi => le_of_not_gt fun hg => hg.not_ge (he hi hg.le)⟩

lemma upgrade {K : ℝ} (ha : Geometry (rotated d j r)) (hu : At d j r U h K) :
    ∃ f, Smooth (rotated d j r).closed f ∧ Solves (rotated d j r) h f ∧
      SupLE (rotated d j r) (f - U h) (h^K) ∧ Fixed d j r f := by
  obtain ⟨u,hu,hb,hf⟩ := hu
  obtain ⟨f,hs,he⟩ := Zoom.smooth_solution ha hu
  refine ⟨f,hs,Folds.solves_congr ha.isOpen hu he
    (fun x hx => (hs x hx).of_le (by simp)),fun x hx => ?_,fun x hx y hy ht => ?_⟩
  · rw [Pi.sub_apply,← he hx]
    exact hb x hx
  rw [← he hx,← he hy,hf x hx y hy ht]

theorem diagonal (ha : Geometry (rotated d j r)) (H : Approx d j r U) :
    ∃ Y, FlatChoice.Chosen (rotated d j r) U Y ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Fixed d j r (Y h) := by
  obtain ⟨m,hm⟩ := Away.select_eventually ((trial H 0).mono fun _ hh => last hh)
  obtain ⟨Y,hY⟩ := Away.select_eventually (hm.mono fun _ hh => upgrade ha hh.1.2.2)
  refine ⟨Y,⟨hY.mono fun _ he => ⟨he.1,he.2.1⟩,fun K => ?_⟩,hY.mono fun _ he => he.2.2.2⟩
  obtain ⟨n,hn⟩ := exists_nat_gt K
  filter_upwards [hm,hY,trial H n,Azimuth.small.eventually (Iic_mem_nhds one_pos)]
    with h ht hy hu hh x hx
  have he : (n:ℝ) ≤ m h := by exact_mod_cast ht.2 n hu
  exact (hy.2.2.1 _ hx).trans (Real.rpow_le_rpow_of_exponent_ge hu.1 hh (hn.le.trans he))

end Corner.Rotary

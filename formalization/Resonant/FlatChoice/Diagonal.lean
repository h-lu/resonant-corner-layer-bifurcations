module
public import Resonant.SmallRoot.Plane
public import Resonant.Away.Branch

@[expose] public noncomputable section
namespace Corner.FlatChoice
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 500000
open Physical Nonlinear Folds Reduce Away
variable {N n k j : ℕ} {d : Data N} {B : Base N} {v : Normal}
    {D : Set (E N)} {U Y : Family N} {u w : Field N} {a b c h K θ M : ℝ}

def Trial (d : Data N) (U : Family N) (h : ℝ) (n : ℕ) :=
  0 < h ∧ n*h < 1 ∧ ∃ u, Solves d h u ∧ SupLE d (u - U h) (h^(n:ℝ))

lemma trial (H : BandRank.Approx d U) (n : ℕ) : ∀ᶠ h in 𝓝[>] (0:ℝ), Trial d U h n := by
  have hn := Azimuth.small.const_mul (n:ℝ)
  rw [mul_zero] at hn
  exact eventually_mem_nhdsWithin.and ((hn.eventually (gt_mem_nhds one_pos)).and (H n))

lemma last (hh : Trial d U h 0) : ∃ n, Trial d U h n ∧ ∀ j, Trial d U h j → j ≤ n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/h)
  have ht : {n | Trial d U h n}.Finite := by
    refine (finite_Iio m).subset fun n hn => ?_
    have h' := (lt_div_iff₀ hh.1).mpr (show (n:ℝ)*h < 1 from hn.2.1)
    exact_mod_cast h'.trans hm
  obtain ⟨n,hn,he⟩ := ht.exists_maximal ⟨0,hh⟩
  exact ⟨n,hn,fun j hj => le_of_not_gt fun hg => hg.not_ge (he hj hg.le)⟩

def Chosen (d : Data N) (U Y : Family N) :=
  (∀ᶠ h in 𝓝[>] (0:ℝ), Smooth d.closed (Y h) ∧ Solves d h (Y h)) ∧
    ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), SupLE d (Y h - U h) (h^K)

lemma smooth (hd : Geometry d) (hu : Solves d h u) (hb : SupLE d (u - w) a) :
    ∃ f, Smooth d.closed f ∧ Solves d h f ∧ SupLE d (f - w) a := by
  obtain ⟨f,hf,he⟩ := Zoom.smooth_solution hd hu
  refine ⟨f,hf,solves_congr hd.isOpen hu he (fun x hx => (hf x hx).of_le (by simp)),fun x hx => ?_⟩
  rw [Pi.sub_apply,← he hx]
  exact hb x hx

theorem diagonal (hd : Geometry d) (H : BandRank.Approx d U) : ∃ Y, Chosen d U Y := by
  obtain ⟨m,hm⟩ := select_eventually ((trial H 0).mono fun _ hh => last hh)
  obtain ⟨Y,hY⟩ := select_eventually (hm.mono fun h hh => by
    obtain ⟨u,hu,hb⟩ := hh.1.2.2
    exact smooth hd hu hb)
  refine ⟨Y,hY.mono fun _ he => ⟨he.1,he.2.1⟩,fun K => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt K
  filter_upwards [hm,hY,trial H n,Azimuth.small.eventually (Iic_mem_nhds one_pos)]
    with h ht hy hu hh x hx
  have he : (n:ℝ) ≤ m h := by exact_mod_cast ht.2 n hu
  exact (hy.2.2 _ hx).trans (Real.rpow_le_rpow_of_exponent_ge hu.1 hh (hn.le.trans he))

end Corner.FlatChoice

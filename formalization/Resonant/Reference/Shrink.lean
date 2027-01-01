module
public import Resonant.Reference.Taper
public import Resonant.Reference.Gluing

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}
variable {A B D : ℝ} {l : ℕ} {F G : ℕ → Family N} {θ : Line}

def weightN (n : ℕ) := (1/2:ℝ)^n
lemma weightN_pos (n : ℕ) : 0 < weightN n := by unfold weightN; positivity

def trim (θ : Line) (a : ℝ) (F : ℕ → Family N) (n : ℕ) : Family N :=
  taper θ a * (F (n+1) - F n)

lemma trim_normal (hn : ∀ i, ∀ h > 0, Neumann d (F i h)) (hh : 0 < h)
    (h1 : Regular d.closed h (F (i+1))) (h2 : Regular d.closed h (F i))
    (θ : Line) (a : ℝ) : Neumann d (trim θ a F i h) := by
  intro x hx n hv
  have hf := ((at_x (h1 x (frontier_subset_closure hx))).differentiableAt (by simp)).hasFDerivAt
  have hg := ((at_x (h2 x (frontier_subset_closure hx))).differentiableAt (by simp)).hasFDerivAt
  refine (DFunLike.congr_fun ((hf.sub hg).const_mul (θ (h/a))).fderiv n).trans ?_
  simp [hn _ _ hh _ hx _ hv]

lemma shrink_term (hf : Controlled d d.closed expo F)
    (hn : ∀ i, ∀ h > 0, Neumann d (F i h)) (ht : Cut θ 1) (i : ℕ) :
    ∃ a ∈ Ioo (0:ℝ) (1/(i+1:ℝ)), ∀ h > 0,
      Neumann d (trim θ a F i h) ∧
      FiniteJet d.closed h (i/4) (weightN i * h^(i/4)) (trim θ a F i) := by
  let k := i/4
  obtain ⟨C,hC,hj⟩ := taper_bound d.closed ht.2.1 k
  have hw := weightN_pos i
  have hp : 0 < weightN i / (2^k*C) := by positivity
  have he : (k:ℝ)+k*expo < (i:ℝ)+2 := by
    have hk : (4:ℝ)*k ≤ i := by exact_mod_cast (Nat.mul_div_le i 4)
    unfold expo
    linarith [(show (0:ℝ) ≤ k by positivity)]
  have hu := (hf i).2.2.jet expo_pos.le he hp
  obtain ⟨r,hr,hb⟩ := (nhdsGT_basis 0).mem_iff.mp
    (hu.and ((hf (i+1)).1.smooth.and (hf i).1.smooth))
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr
    (show (0:ℝ) < 1/(i+1:ℝ) by positivity))
  refine ⟨a,⟨ha,(lt_min_iff.mp ha').2⟩,fun h hh => ?_⟩
  rcases lt_or_ge a h with hl|hl
  · have he : (0 : Family N) =ᶠ[𝓝 h] trim θ a F i := taper_off ht ha hl _
    refine ⟨?_,((jet_zero d.closed h k).mono (by positivity :
      0 ≤ weightN i * h^k)).congr (SameJet.of_param he)⟩
    rw [← he.eq_of_nhds]
    intro x _ n _
    simp
  obtain ⟨hg,h1,h2⟩ := hb (show h ∈ Ioo 0 r from ⟨hh,hl.trans_lt (lt_min_iff.mp ha').1⟩)
  refine ⟨trim_normal hn hh h1 h2 _ _,?_⟩
  have hu := (hj a h hh hl).mul hg hC.le (mul_nonneg hp.le (Real.rpow_nonneg hh.le _))
  rw [Real.rpow_natCast,← mul_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)^k*C ≠ 0)] at hu
  exact hu

structure Selected (d : Data N) (F G : ℕ → Family N) : Prop where
  eventual : ∀ n, ∀ᶠ h in 𝓝[>] (0:ℝ), G n h = (F (n+1)-F n) h
  local_fin : ∀ h > 0, ∀ᶠ m in atTop, ∀ᶠ t in 𝓝 h, ∀ i ≥ m, G i t = 0
  boundary : ∀ n, ∀ h > 0, Neumann d (G n h)
  estimate : ∀ n, ∀ h > 0, FiniteJet d.closed h (n/4) (weightN n * h^(n/4)) (G n)

lemma select_terms (hf : Controlled d d.closed expo F)
    (hn : ∀ i, ∀ h > 0, Neumann d (F i h)) : ∃ G, Selected d F G := by
  obtain ⟨θ,hθ⟩ := cut_exists one_pos
  choose a ha hb using shrink_term hf hn hθ
  refine ⟨fun i => trim θ (a i) F i,fun n => taper_on hθ _ _,?_,
    fun n h hh => (hb n h hh).1,fun n h hh => (hb n h hh).2⟩
  intro h hh
  have hu : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (ha n).1.le) (fun n => (ha n).2.le)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds (half_pos hh)))
  filter_upwards [eventually_ge_atTop m] with k hk
  filter_upwards [lt_mem_nhds (half_lt_self hh)] with t ht i hi
  have he : (0 : Family N) =ᶠ[𝓝 t] trim θ (a i) F i :=
    taper_off hθ (ha i).1 (lt_trans (hm _ (hk.trans hi)) ht) _
  exact he.eq_of_nhds.symm

end Corner.RefBuild

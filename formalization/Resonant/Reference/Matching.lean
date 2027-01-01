module
public import Resonant.Reference.InnerBounds
public import Resonant.Reference.Tube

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
variable {W : Coeff N} {l : ℕ} {A : ℕ → Family N} {e : Line}

lemma far_cap (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K) (hr : Smooth O ρ)
    (hσ : Side σ) (hs : ∀ x ∈ K, 0 < σ * ρ x) (hq : Positive O q)
    (he : ∀ x ∈ O, d.q x = q x * ρ x) :
    Near K (fun h x => h * sample ρ h (model q σ) x) (fixed (fun x => |d.q x|)) := by
  have hp : ContinuousOn (fun x => σ * ρ x) K := continuousOn_const.mul
    (fun x hx => (hr x (hk hx)).continuousAt.continuousWithinAt : ContinuousOn ρ K)
  obtain ⟨c,hc',hlo⟩ := compact_lower hc hp hs
  filter_upwards [Ioo_mem_nhdsGT (half_pos hc')] with h hh x hx
  have ht : 2*h < σ * ρ x := by linarith [hh.2,hlo _ hx]
  have hu : ContinuousAt (fun z : ℝ × E N => σ * ρ z.2 - 2*z.1) (h,x) :=
    (continuousAt_const.mul ((hr x (hk hx)).continuousAt.comp continuousAt_snd)).sub
      (continuousAt_const.mul continuousAt_fst)
  filter_upwards [hu.eventually (lt_mem_nhds (sub_pos.mpr ht)),
    continuousAt_fst.eventually (lt_mem_nhds hh.1),
    continuousAt_snd.eventually (ho.eventually_mem (hk hx))] with ⟨t,y⟩ ht hp hy
  change 0 < t at hp
  change 0 < σ * ρ y - 2*t at ht
  have hb : 2 < σ * (ρ y / t) := by rw [← mul_div_assoc]; exact (lt_div_iff₀ hp).mpr (by linarith)
  have ha : |ρ y| = σ * ρ y := by
    calc
      _ = |σ * ρ y| := by rw [abs_mul,hσ.abs,one_mul]
      _ = _ := abs_of_pos (by linarith)
  change t * (q y * step 1 (σ * (ρ y/t))) = |d.q y|
  rw [step_high _ hb.le,zpow_one,he _ hy,abs_mul,abs_of_pos (hq.2 _ hy),ha]
  field_simp

lemma Inner.far_lead (hw : Inner v d O S ρ p q W) (ho : IsOpen O) (hk : K ⊆ O)
    (hc : IsCompact K) (hr : Smooth O ρ) (hn : ∀ x ∈ K, ρ x ≠ 0) (hq : Positive O q)
    (he : ∀ x ∈ O, d.q x = q x * ρ x) (a : ℝ) :
    Est K 0 a (inside d ρ W 0 - fixed d.m) := by
  refine halves_strict hc (fun _ hx => hr _ (hk hx)) hn (fun σ hσ T hs hc ht => ?_)
  have h := scan_away ho (hs.trans hk) hc hr zero_lt_one hσ ht (hw.tails σ hσ (-⌈a⌉))
  unfold scan at h
  simp only [Real.rpow_one,Int.cast_neg,neg_one_mul,neg_neg] at h
  apply ((id_est T 0).times h (c := a) (by linarith [Int.le_ceil a])).congr
  filter_upwards [far_cap ho (hs.trans hk) hc hr hσ ht hq he] with t ht x hx
  filter_upwards [ht x hx] with ⟨u,y⟩ hu
  change u * sample ρ u (model q σ) y = |d.q y| at hu
  simp [joint,inside,innerSum,trunc,value,fixed,Data.m,sample,← hu,mul_sub]

lemma Inner.far_first (hw : Inner v d O S ρ p q W) (ho : IsOpen O) (hk : K ⊆ O)
    (hc : IsCompact K) (hr : Smooth O ρ) (hn : ∀ x ∈ K, ρ x ≠ 0) :
    Est K 0 3 (inside d ρ W 1 - inside d ρ W 0) := by
  have h := both_away ho hk hc hr hn (hw.bound 1)
  have hh := (pow_est K 0 2).times h (c := 3) (by norm_num [idx])
  exact hh.congr (near_on (subset_univ _) isOpen_univ fun _ _ _ _ => by
    simp [inside,innerSum,trunc,Finset.sum_range_succ,value,sample]; ring)

lemma Inner.far (hw : Inner v d O S ρ p q W) (ho : IsOpen O) (hk : K ⊆ O)
    (hc : IsCompact K) (hr : Smooth O ρ) (hn : ∀ x ∈ K, ρ x ≠ 0) (hq : Positive O q)
    (he : ∀ x ∈ O, d.q x = q x * ρ x) (l : ℕ) :
    Est K 0 3 (inside d ρ W l - fixed d.m) := by
  induction l with
  | zero => exact hw.far_lead ho hk hc hr hn hq he _
  | succ l ih =>
    rw [← sub_add_sub_cancel _ (inside d ρ W l)]
    refine Est.add ?_ ih
    cases l with
    | zero => exact hw.far_first ho hk hc hr hn
    | succ l => exact (hw.incr (view_away ho hk hc hr hn) _).lower (by push_cast; linarith)


open Outside Physical
variable {T : Collar d} {D : Set (E N)}

def Controlled (d : Data N) (K : Set (E N)) (L : ℝ) (A : ℕ → Family N) :=
  ∀ l : ℕ, Est K L 0 (A l) ∧ Est K L (l-1) (Corner.residual d (A l)) ∧
    Est K L (l+2) (A (l+1) - A l)

lemma Tube.control (hw : Tube v d D T W) (hd : Geometry d)
    (ht : View (region T) K T.ρ L) : Controlled d K L (inside d T.ρ W) :=
  fun l => ⟨Inner.tube_est hw ht (smooth_mean hd T) l,
    Inner.error hw ht (smooth_mean hd T) (fun _ hx => coord_unit hd hx)
      (fun _ hx => ratio_mul hd hx) l,Inner.incr hw ht l⟩

lemma Tube.full (hw : Tube v d D T W) (hd : Geometry d)
    (hk : K ⊆ region T) (hc : IsCompact K) : Controlled d K 1 (inside d T.ρ W) :=
  hw.control hd (view_full (region_open T) hk hc (coord_smooth T))

lemma Tube.away (hw : Tube v d D T W) (hd : Geometry d)
    (hk : K ⊆ region T) (hc : IsCompact K) (hn : ∀ x ∈ K, T.ρ x ≠ 0) :
    Controlled d K 0 (inside d T.ρ W) ∧
      ∀ l, Est K 0 3 (inside d T.ρ W l - fixed d.m) :=
  ⟨hw.control hd (view_away (region_open T) hk hc (coord_smooth T) hn),
   Inner.far hw (region_open T) hk hc (coord_smooth T) hn (ratio_pos hd T)
     (fun _ hx => ratio_mul hd hx)⟩

end Corner.RefBuild

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BinaryEdge
open Set

variable {ι : Type*}

def Binary (x : ι → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1
def Agree (x y z : ι → ℝ) : Prop := ∀ i, x i = y i → z i = x i

lemma mix_agree {x y u v : ι → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hx : Binary x)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (h : Agree x y (a • u+b • v)) : Agree x y u ∧ Agree x y v := by
  have hcoord (i : ι) (hxy : x i = y i) : u i = x i ∧ v i = x i := by
    have hh := h i hxy
    change a * u i + b * v i = x i at hh
    rcases hx i with hi | hi
    · rw [hi] at hh ⊢
      have h1 := mul_nonneg ha.le (hu i).1
      have h2 := mul_nonneg hb.le (hv i).1
      have hu' : a * u i = 0 := by linarith
      have hv' : b * v i = 0 := by linarith
      exact ⟨(mul_eq_zero.mp hu').resolve_left ha.ne',
        (mul_eq_zero.mp hv').resolve_left hb.ne'⟩
    · rw [hi] at hh ⊢
      have h1 := mul_nonneg ha.le (sub_nonneg.mpr (hu i).2)
      have h2 := mul_nonneg hb.le (sub_nonneg.mpr (hv i).2)
      have hu' : a * (1-u i) = 0 := by nlinarith
      have hv' : b * (1-v i) = 0 := by nlinarith
      exact ⟨by linarith [(mul_eq_zero.mp hu').resolve_left ha.ne'],
        by linarith [(mul_eq_zero.mp hv').resolve_left hb.ne']⟩
  exact ⟨fun i hi => (hcoord i hi).1,fun i hi => (hcoord i hi).2⟩

lemma on_segment_agrees {x y z : ι → ℝ} (hz : z ∈ segment ℝ x y) :
    Agree x y z := by
  rcases hz with ⟨a,b,_,_,hab,rfl⟩
  intro i h
  change a * x i+b*y i=x i
  rw [←h,←add_mul,hab,one_mul]

/-- A binary-polytope edge certified by a coordinate unique at the second endpoint
in the face of common coordinates. -/
theorem edge_of_unique_coordinate {P : Set (ι → ℝ)} {x y : ι → ℝ}
    (hx : x ∈ P) (hy : y ∈ P) (hb : ∀ z ∈ P, Binary z)
    (j : ι) (hjx : x j = 0) (hjy : y j = 1)
    (unique : ∀ z ∈ P, Agree x y z → z j = 1 → z = y) :
    IsExtreme ℝ (convexHull ℝ P) (segment ℝ x y) := by
  classical
  let d (i : ι) (z : ι → ℝ) := if x i = 0 then z i else 1-z i
  have hconv : ∀ z ∈ convexHull ℝ P, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (Agree x y z → ∀ i, x i ≠ y i → z j ≤ d i z) := by
    apply convexHull_min (t := {z | (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      (Agree x y z → ∀ i, x i ≠ y i → z j ≤ d i z)})
    · intro z hz
      refine ⟨fun i => ?_,fun h i hi => ?_⟩
      · rcases hb z hz i with h|h <;> rw [h] <;> norm_num
      · rcases hb z hz j with hj|hj
        · rcases hb z hz i with h|h <;> rw [hj] <;> simp [d,h] <;> split <;> norm_num
        · have hzEq := unique z hz h hj
          subst z
          rcases hb x hx i with h0|h1 <;> rcases hb y hy i with k0|k1 <;>
            simp_all [d]
    · intro u hu v hv a b ha hb' hab
      change (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
        (Agree x y u → ∀ i, x i ≠ y i → u j ≤ d i u) at hu
      change (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧
        (Agree x y v → ∀ i, x i ≠ y i → v j ≤ d i v) at hv
      refine ⟨fun i => ?_,fun h i hi => ?_⟩
      · change 0 ≤ a*u i+b*v i ∧ a*u i+b*v i ≤ 1
        have hu' := mul_le_mul_of_nonneg_left (hu.1 i).2 ha
        have hv' := mul_le_mul_of_nonneg_left (hv.1 i).2 hb'
        exact ⟨add_nonneg (mul_nonneg ha (hu.1 i).1) (mul_nonneg hb' (hv.1 i).1), by linarith⟩
      · rcases ha.eq_or_lt with h0|ha'
        · have h1 : b = 1 := by linarith
          subst a
          subst b
          simpa only [zero_smul, one_smul, zero_add] using hv.2 (by simpa only [zero_smul,one_smul,zero_add] using h) i hi
        rcases hb'.eq_or_lt with h0|hb''
        · have h1 : a = 1 := by linarith
          subst a
          subst b
          simpa only [zero_smul, one_smul, add_zero] using hu.2 (by simpa only [zero_smul,one_smul,add_zero] using h) i hi
        obtain ⟨hau,hav⟩ := mix_agree ha' hb'' hab (hb x hx) hu.1 hv.1 h
        have h1 := mul_le_mul_of_nonneg_left (hu.2 hau i hi) ha
        have h2 := mul_le_mul_of_nonneg_left (hv.2 hav i hi) hb'
        by_cases hxi : x i = 0
        · simp only [d,hxi,if_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1 h2 ⊢
          linarith
        · simp only [d,hxi,if_false,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1 h2 ⊢
          nlinarith
  constructor
  · exact segment_subset_convexHull hx hy
  intro u hu v hv z hz hzu
  rcases hzu with ⟨a,b,ha,hb',hab,rfl⟩
  obtain ⟨hau,hav⟩ := mix_agree ha hb' hab (hb x hx) (hconv u hu).1
    (hconv v hv).1 (on_segment_agrees hz)
  have huLine (i : ι) (hi : x i ≠ y i) : u j = d i u := by
    have hp := (hconv u hu).2 hau i hi
    have hq := (hconv v hv).2 hav i hi
    rcases hz with ⟨c,e,_,_,hce,heq⟩
    have hJ := congrFun heq j
    have hI := congrFun heq i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hjx,hjy,mul_zero,mul_one,zero_add] at hJ
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hI
    rcases hb x hx i with h0|h1 <;> rcases hb y hy i with k0|k1
    · exact False.elim (hi (h0.trans k0.symm))
    · simp only [d,h0,if_true] at hp hq ⊢
      rw [h0,k1,mul_zero,mul_one,zero_add] at hI
      by_contra hn
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hp hn) ha
      have hle := mul_le_mul_of_nonneg_left hq hb'.le
      linarith
    · simp only [d,h1,one_ne_zero,if_false] at hp hq ⊢
      rw [h1,k0,mul_one,mul_zero,add_zero] at hI
      by_contra hn
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hp hn) ha
      have hle := mul_le_mul_of_nonneg_left hq hb'.le
      nlinarith
    · exact False.elim (hi (h1.trans k1.symm))
  refine ⟨1-u j,u j,by linarith [((hconv u hu).1 j).2],((hconv u hu).1 j).1,by ring,?_⟩
  funext i
  change (1-u j)*x i+u j*y i=u i
  by_cases hi : x i = y i
  · rw [←hi,hau i hi]
    ring
  · have hl := huLine i hi
    rcases hb x hx i with h0|h1 <;> rcases hb y hy i with k0|k1
    · exact False.elim (hi (h0.trans k0.symm))
    · simp [d,h0] at hl
      simpa [h0,k1] using hl
    · simp [d,h1] at hl
      simp [h1,k0]
      linarith
    · exact False.elim (hi (h1.trans k1.symm))

end BinaryEdge
namespace SinkEdge
open Set Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Edges (V : Type*) := V → V → Prop

def Skel (E : Edges V) : Edges V := fun i j => E i j ∨ E j i
def DAG (E : Edges V) : Prop := ∃ r : V → ℕ, ∀ i j, E i j → r i < r j
def Sink (E : Edges V) (v : V) : Prop := ∀ i, ¬ E v i
def ClosedNbr (E : Edges V) (v : V) : Set V := {i | i = v ∨ Skel E i v}

def makeSink (E : Edges V) (v : V) : Edges V :=
  fun i j => if j = v then i ≠ v ∧ Skel E i v else i ≠ v ∧ E i j

def Witness (E : Edges V) (S : Set V) (j : V) : Prop :=
  j ∈ S ∧ ∀ i ∈ S, i ≠ j → E i j

noncomputable def imset (E : Edges V) (S : Set V) : ℝ :=
  if ∃ j, Witness E S j then 1 else 0

theorem binary (E : Edges V) : BinaryEdge.Binary (imset E) := by
  intro S
  unfold imset
  split <;> simp

lemma makeSink_dag {E : Edges V} (h : DAG E) (v : V) : DAG (makeSink E v) := by
  obtain ⟨r,hr⟩ := h
  classical
  refine ⟨fun i => if i = v then Finset.univ.sup r + 1 else r i,?_⟩
  intro i j hij
  unfold makeSink at hij
  by_cases hj : j=v
  · have h := (if_pos hj : (if j=v then i ≠ v ∧ Skel E i v else i ≠ v ∧ E i j) = _)
    rw [h] at hij
    simp only [hj, if_true,hij.1,if_false]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ i))
  · simp [hj] at hij
    simpa [hj,hij.1] using hr i j hij.2

lemma makeSink_skel {E : Edges V} (h : DAG E) (v : V) : Skel (makeSink E v) = Skel E := by
  obtain ⟨r,hr⟩ := h
  have ir (i : V) : ¬ E i i := fun hi => (Nat.lt_irrefl _) (hr i i hi)
  funext i j
  by_cases hi : i=v <;> by_cases hj : j=v
  · subst i; subst j; simp [Skel,makeSink,ir]
  · subst i; simp [Skel,makeSink,hj,or_comm]
  · subst j; simp [Skel,makeSink,hi]
  · simp [Skel,makeSink,hi,hj]

lemma makeSink_is_sink (E : Edges V) (v : V) : Sink (makeSink E v) v := by
  intro i
  unfold makeSink
  split <;> simp

lemma makeSink_off (E : Edges V) {v : V} {S : Set V} (hv : v ∉ S) :
    imset (makeSink E v) S = imset E S := by
  have hiff : (∃ j, Witness (makeSink E v) S j) ↔ ∃ j, Witness E S j := by
    apply exists_congr
    intro j
    constructor <;> rintro ⟨hj,h⟩ <;> refine ⟨hj, fun i hi hij => ?_⟩
    · simpa [makeSink, ne_of_mem_of_not_mem hj hv, ne_of_mem_of_not_mem hi hv] using h i hi hij
    · simpa [makeSink, ne_of_mem_of_not_mem hj hv, ne_of_mem_of_not_mem hi hv] using h i hi hij
  simp [imset,hiff]

lemma witness_closed_iff {E H : Edges V} {v : V} (hsk : Skel H = Skel E)
    (hu : ∀ j ∈ ClosedNbr E v,
          (∀ i ∈ ClosedNbr E v, i ≠ j → Skel E i j) → j = v) :
    (∃ j, Witness H (ClosedNbr E v) j) ↔
      (∀ i, Skel E i v → i ≠ v → H i v) := by
  constructor
  · rintro ⟨j,hj,h⟩
    have he := hu j hj (fun i hi hij => by rw [←hsk]; exact Or.inl (h i hi hij))
    subst j
    exact fun i hi hne => h i (Or.inr hi) hne
  · intro h
    refine ⟨v,Or.inl rfl,fun i hi hij => ?_⟩
    rcases hi with he|he
    · exact (hij he).elim
    · exact h i he hij

lemma sink_imsets_on {E H : Edges V} {v : V} {S : Set V} (hsk : Skel E = Skel H)
    (he : Sink E v) (hh : Sink H v) (hv : v ∈ S) :
    imset E S = imset H S := by
  have ew (F : Edges V) (hf : Sink F v) :
      (∃ j, Witness F S j) ↔ ∀ i ∈ S, i ≠ v → Skel F i v := by
    constructor
    · rintro ⟨j,hj,h⟩
      have hEq : j = v := by
        by_contra hjv
        exact hf j (h v hv (Ne.symm hjv))
      subst j
      exact fun i hi hn => Or.inl (h i hi hn)
    · intro h
      refine ⟨v,hv,fun i hi hn => ?_⟩
      exact (h i hi hn).resolve_right (hf i)
  simp only [imset, ew E he, ew H hh, hsk]

noncomputable def cim (G : Edges V) : Set (Set V → ℝ) :=
  convexHull ℝ {x | ∃ E : Edges V, DAG E ∧ Skel E = G ∧ x = imset E}

theorem forced_sink_edge {E : Edges V} (hdag : DAG E) (v : V)
    (hu : ∀ j ∈ ClosedNbr E v,
          (∀ i ∈ ClosedNbr E v, i ≠ j → Skel E i j) → j = v)
    (hne : imset E ≠ imset (makeSink E v)) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  have hsk := makeSink_skel hdag v
  have hySink := makeSink_is_sink E v
  have hey : imset (makeSink E v) (ClosedNbr E v) = 1 := by
    unfold imset
    rw [if_pos ((witness_closed_iff hsk hu).2 (fun i hi hn => by simp [makeSink,hi,hn]))]
  have hex : imset E (ClosedNbr E v) = 0 := by
    unfold imset
    apply if_neg
    intro h
    have hIn := (witness_closed_iff rfl hu).1 h
    obtain ⟨r,hr⟩ := hdag
    have heSink : Sink E v := by
      intro i hi
      by_cases hn : i=v
      · subst i; exact (Nat.lt_irrefl _) (hr _ _ hi)
      · exact (Nat.lt_asymm (hr _ _ hi)) (hr _ _ (hIn _ (Or.inr hi) hn))
    apply hne
    funext S
    by_cases hs : v ∈ S
    · exact sink_imsets_on hsk.symm heSink hySink hs
    · exact (makeSink_off E hs).symm
  unfold cim
  refine BinaryEdge.edge_of_unique_coordinate (P := {x | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧ x = imset F})
    ⟨E,hdag,rfl,rfl⟩ ⟨makeSink E v,makeSink_dag hdag v,hsk,rfl⟩
    (fun _ ⟨F,_,_,h⟩ => h ▸ binary F) (ClosedNbr E v) hex hey ?_
  rintro _ ⟨F,hF,hSk,rfl⟩ hAgree hCoord
  have hW : ∃ j, Witness F (ClosedNbr E v) j := by
    by_contra hh
    simp [imset,hh] at hCoord
  have hIn := (witness_closed_iff hSk hu).1 hW
  obtain ⟨r,hr⟩ := hF
  have hFSink : Sink F v := by
    intro i hi
    by_cases hn : i=v
    · subst i; exact (Nat.lt_irrefl _) (hr _ _ hi)
    · exact (Nat.lt_asymm (hr _ _ hi)) (hr _ _ (hIn _ (by rw [←hSk]; exact Or.inr hi) hn))
  funext S
  by_cases hs : v ∈ S
  · exact sink_imsets_on (hSk.trans hsk.symm) hFSink hySink hs
  · exact (hAgree S (makeSink_off E hs).symm).trans (makeSink_off E hs).symm

theorem triangle_free_local {E : Edges V} (hdag : DAG E) (v : V)
    (hInd : ∀ i j, Skel E i v → Skel E j v → i ≠ j → ¬ Skel E i j)
    (two : ∃ i j, Skel E i v ∧ Skel E j v ∧ i ≠ j)
    (hne : imset E ≠ imset (makeSink E v)) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  apply forced_sink_edge hdag v _ hne
  rintro j (hEq|hNbr) hAll
  · exact hEq
  · obtain ⟨a,b,ha,hb,hab⟩ := two
    by_contra _
    by_cases haj : a=j
    · have hbj : b ≠ j := fun h => hab (haj.trans h.symm)
      exact hInd b j hb hNbr hbj (hAll b (Or.inr hb) hbj)
    · exact hInd a j ha hNbr haj (hAll a (Or.inr ha) haj)

end SinkEdge

#print axioms BinaryEdge.edge_of_unique_coordinate
#print axioms SinkEdge.forced_sink_edge
#print axioms SinkEdge.triangle_free_local
namespace SinkEdge
open Set Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def Third (S : Set V) (v u : V) : Prop := ∃ w ∈ S, w ≠ v ∧ w ≠ u

omit [Fintype V] in
lemma witness_leaf {F G : Edges V} {S : Set V} {v u j : V}
    (hsk : Skel F = G) (hLeaf : ∀ i, G i v → i = u)
    (hv : v ∈ S) (h3 : Third S v u) (hW : Witness F S j) : j = u := by
  by_cases hjv : j = v
  · subst j
    obtain ⟨w,hw,hwv,hwu⟩ := h3
    have hh : G w v := by rw [←hsk]; exact Or.inl (hW.2 w hw hwv)
    exact (hwu (hLeaf w hh)).elim
  · apply hLeaf
    rw [←hsk]
    exact Or.inr (hW.2 v hv (Ne.symm hjv))

lemma leaf_pair_agrees {F : Edges V} {S : Set V} {v u : V}
    (_huv : u ≠ v) (hsk : Skel F u v) (hv : v ∈ S) (h3 : ¬ Third S v u) :
    imset F S = 1 := by
  have hmem : ∀ w ∈ S, w = v ∨ w = u := by
    intro w hw
    by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr (by_contra fun h' => h3 ⟨w,hw,h,h'⟩)
  unfold imset
  apply if_pos
  by_cases hu : u ∈ S
  · rcases hsk with h|h
    · refine ⟨v,hv,fun w hw hwv => ?_⟩
      rcases hmem w hw with e|e
      · exact (hwv e).elim
      · simpa [e] using h
    · refine ⟨u,hu,fun w hw hwu => ?_⟩
      rcases hmem w hw with e|e
      · simpa [e] using h
      · exact (hwu e).elim
  · refine ⟨v,hv,fun w hw hwv => ?_⟩
    rcases hmem w hw with e|e
    · exact (hwv e).elim
    · exact (hu (e ▸ hw)).elim

lemma leaf_sink_zero {F G : Edges V} {S : Set V} {v u : V}
    (hsk : Skel F = G) (hLeaf : ∀ i, G i v → i = u)
    (huv : u ≠ v) (hSink : Sink F v) (hv : v ∈ S) (h3 : Third S v u) :
    imset F S = 0 := by
  unfold imset
  apply if_neg
  rintro ⟨j,hj⟩
  have h := witness_leaf hsk hLeaf hv h3 hj
  subst j
  exact hSink u (hj.2 v hv huv.symm)

theorem leaf_forced_sink_edge {E : Edges V} (hDag : DAG E) (v u : V)
    (huv : u ≠ v) (hAdj : Skel E u v)
    (hLeaf : ∀ i, Skel E i v → i = u)
    (hne : imset E ≠ imset (makeSink E v)) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  have hs := makeSink_skel hDag v
  have hDst := makeSink_is_sink E v
  have hOut : E v u := by
    by_contra hn
    have hSnk : Sink E v := by
      intro i hi
      have he := hLeaf i (Or.inr hi)
      subst i
      exact hn hi
    apply hne
    funext S
    by_cases hv : v ∈ S
    · exact sink_imsets_on hs.symm hSnk hDst hv
    · exact (makeSink_off E hv).symm
  let T : Set V := {w | w = u ∨ E w u}
  have hTv : v ∈ T := Or.inr hOut
  have hTu : u ∈ T := Or.inl rfl
  have hOld : imset E T = 1 := by
    unfold imset
    apply if_pos
    refine ⟨u,hTu,?_⟩
    rintro i (h|h) hn
    · exact (hn h).elim
    · exact h
  have h3T : Third T v u := by
    by_contra hNo
    apply hne
    funext S
    by_cases hv : v ∈ S
    · by_cases h3 : Third S v u
      · rw [leaf_sink_zero hs hLeaf huv hDst hv h3]
        unfold imset
        apply if_neg
        rintro ⟨j,hj⟩
        have hEq := witness_leaf rfl hLeaf hv h3 hj
        subst j
        obtain ⟨w,hw,hwv,hwu⟩ := h3
        exact hNo ⟨w,Or.inr (hj.2 w hw hwu),hwv,hwu⟩
      · have hAdj' : Skel (makeSink E v) u v := by rw [hs]; exact hAdj
        rw [leaf_pair_agrees huv hAdj hv h3,leaf_pair_agrees huv hAdj' hv h3]
    · exact (makeSink_off E hv).symm
  have hNew := leaf_sink_zero hs hLeaf huv hDst hTv h3T
  rw [segment_symm]
  unfold cim
  refine BinaryEdge.edge_of_unique_coordinate
    (P := {x | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧ x = imset F})
    ⟨makeSink E v,makeSink_dag hDag v,hs,rfl⟩ ⟨E,hDag,rfl,rfl⟩
    (fun _ ⟨F,_,_,h⟩ => h ▸ binary F) T hNew hOld ?_
  rintro _ ⟨F,_,hF,rfl⟩ hAgree hCoord
  have hWitness : ∃ j, Witness F T j := by
    by_contra nh
    simp [imset,nh] at hCoord
  obtain ⟨j,hj⟩ := hWitness
  have he := witness_leaf hF hLeaf hTv h3T hj
  subst j
  funext S
  by_cases hSame : imset (makeSink E v) S = imset E S
  · exact (hAgree S hSame).trans hSame
  have hv : v ∈ S := by
    by_contra h
    exact hSame (makeSink_off E h)
  have h3 : Third S v u := by
    by_contra hNo
    have hAdj' : Skel (makeSink E v) u v := by rw [hs]; exact hAdj
    apply hSame
    rw [leaf_pair_agrees huv hAdj hv hNo,leaf_pair_agrees huv hAdj' hv hNo]
  have hz := leaf_sink_zero hs hLeaf huv hDst hv h3
  have hW : ∃ j, Witness E S j := by
    by_contra nh
    exact hSame (hz.trans (if_neg nh).symm)
  obtain ⟨k,hk⟩ := hW
  have hEq := witness_leaf rfl hLeaf hv h3 hk
  subst k
  have hRest : Witness F S u := by
    refine ⟨hk.1,fun i hi hn => ?_⟩
    exact hj.2 i (Or.inr (hk.2 i hi hn)) hn
  simp only [imset,if_pos (show ∃ j, Witness F S j from ⟨u,hRest⟩),
    if_pos (show ∃ j, Witness E S j from ⟨u,hk⟩)]

end SinkEdge
#print axioms SinkEdge.leaf_forced_sink_edge
namespace SinkEdge
open Set Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem all_triangle_free_sink_moves {E : Edges V} (hDag : DAG E) (v : V)
    (hInd : ∀ i j, Skel E i v → Skel E j v → i ≠ j → ¬ Skel E i j) :
    imset E = imset (makeSink E v) ∨
      IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  by_cases hEq : imset E = imset (makeSink E v)
  · exact Or.inl hEq
  right
  by_cases hTwo : ∃ i j, Skel E i v ∧ Skel E j v ∧ i ≠ j
  · exact triangle_free_local hDag v hInd hTwo hEq
  by_cases hOne : ∃ u, Skel E u v
  · obtain ⟨u,hu⟩ := hOne
    have huv : u ≠ v := by
      rintro rfl
      obtain ⟨r,hr⟩ := hDag
      rcases hu with h|h <;> exact (Nat.lt_irrefl _) (hr _ _ h)
    refine leaf_forced_sink_edge hDag v u huv hu (fun i hi => ?_) hEq
    by_contra hh
    exact hTwo ⟨i,u,hi,hu,hh⟩
  exact (hEq (funext fun S => by
    by_cases hv : v ∈ S
    · exact sink_imsets_on (makeSink_skel hDag v).symm
        (fun i hi => hOne ⟨i,Or.inr hi⟩) (makeSink_is_sink E v) hv
    · exact (makeSink_off E hv).symm)).elim

end SinkEdge
#print axioms SinkEdge.all_triangle_free_sink_moves

namespace BinaryEdge
open Set
variable {ι : Type*}

theorem hull_bounds {P : Set (ι → ℝ)} (hb : ∀ x ∈ P, Binary x)
    {x : ι → ℝ} (hx : x ∈ convexHull ℝ P) : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  refine convexHull_min (t := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}) ?_ ?_ hx
  · intro x hx i
    rcases hb x hx i with h|h <;> rw [h] <;> norm_num
  · intro x hx y hy a b ha hb hab i
    change 0 ≤ a*x i+b*y i ∧ a*x i+b*y i ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), by
      linarith [mul_le_mul_of_nonneg_left (hx i).2 ha, mul_le_mul_of_nonneg_left (hy i).2 hb]⟩

def Matches (K : Set ι) (c : ι → ℝ) (x : ι → ℝ) : Prop := ∀ i ∈ K, x i = c i

lemma mix_matches {K : Set ι} {c x y : ι → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hc : Binary c) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (h : Matches K c (a • x+b • y)) : Matches K c x ∧ Matches K c y := by
  classical
  let d : ι → ℝ := fun i => if i ∈ K then c i else c i + 1
  have h' : Agree c d (a • x+b • y) := by
    intro i hi
    by_cases hki : i ∈ K
    · exact h i hki
    · simp [d,hki] at hi
  obtain ⟨hl,hr⟩ := mix_agree ha hb hab hc hx hy h'
  exact ⟨fun i hi => hl i (by simp [d,hi]),fun i hi => hr i (by simp [d,hi])⟩

theorem fixed_coordinates_face {P : Set (ι → ℝ)} (hb : ∀ x ∈ P, Binary x)
    (K : Set ι) {c : ι → ℝ} (hc : Binary c) :
    IsExtreme ℝ (convexHull ℝ P) (convexHull ℝ (P ∩ {x | Matches K c x})) := by
  have hSub := convexHull_mono (𝕜 := ℝ) (show P ∩ {x | Matches K c x} ⊆ P from inter_subset_left)
  have hMem : convexHull ℝ (P ∩ {x | Matches K c x}) ⊆ {x | Matches K c x} := by
    apply convexHull_min inter_subset_right
    intro x hx y hy a b _ _ hab i hi
    change a*x i+b*y i=c i
    rw [hx i hi,hy i hi,←add_mul,hab,one_mul]
  have hBack : ∀ x ∈ convexHull ℝ P, Matches K c x → x ∈ convexHull ℝ
      (P ∩ {x | Matches K c x}) := by
    have hs : convexHull ℝ P ⊆ {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (Matches K c x → x ∈ convexHull ℝ (P ∩ {x | Matches K c x}))} := by
      apply convexHull_min
      · intro x hx
        exact ⟨hull_bounds hb (subset_convexHull ℝ P hx), fun h => subset_convexHull _ _ ⟨hx,h⟩⟩
      · intro x hx y hy a b ha hb' hab
        refine ⟨fun i => ?_,fun hm => ?_⟩
        · change 0 ≤ a*x i+b*y i ∧ a*x i+b*y i ≤ 1
          exact ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb' (hy.1 i).1), by
            linarith [mul_le_mul_of_nonneg_left (hx.1 i).2 ha,mul_le_mul_of_nonneg_left (hy.1 i).2 hb']⟩
        · rcases ha.eq_or_lt with he|hlt
          · have hb1 : b=1 := by linarith
            subst a; subst b
            simpa only [zero_smul,one_smul,zero_add] using hy.2 (by simpa only [zero_smul,one_smul,zero_add] using hm)
          rcases hb'.eq_or_lt with he|hlt'
          · have ha1 : a=1 := by linarith
            subst a; subst b
            simpa only [zero_smul,one_smul,add_zero] using hx.2 (by simpa only [zero_smul,one_smul,add_zero] using hm)
          obtain ⟨hx',hy'⟩ := mix_matches hlt hlt' hab hc hx.1 hy.1 hm
          exact convex_convexHull ℝ _ (hx.2 hx') (hy.2 hy') ha hb' hab
    exact fun x hx => (hs hx).2
  refine ⟨hSub,?_⟩
  intro x hx y hy z hz hz'
  obtain ⟨a,b,ha,hb',hab,rfl⟩ := hz'
  exact hBack x hx (mix_matches ha hb' hab hc (hull_bounds hb hx) (hull_bounds hb hy) (hMem hz)).1
end BinaryEdge
#print axioms BinaryEdge.fixed_coordinates_face

namespace SinkEdge
open Set Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Del (v : V) := {i : V // i ≠ v}
def restrict (E : Edges V) (v : V) : Edges (Del v) := fun i j => E i j
noncomputable def liftEdges (E : Edges V) (v : V) (H : Edges (Del v)) : Edges V :=
  fun i j => if hi : i ≠ v then if hj : j ≠ v then H ⟨i,hi⟩ ⟨j,hj⟩ else Skel E i v else False

lemma restrict_dag {E : Edges V} (v : V) (h : DAG E) : DAG (restrict E v) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨fun i => r i, fun i j => hr i j⟩

lemma lift_dag {E : Edges V} {v : V} {H : Edges (Del v)} (h : DAG H) :
    DAG (liftEdges E v H) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨fun i => if hi : i ≠ v then r ⟨i,hi⟩ else Finset.univ.sup r+1, ?_⟩
  intro i j hE
  by_cases hi : i ≠ v
  · by_cases hj : j ≠ v
    · simpa [hi,hj] using hr ⟨i,hi⟩ ⟨j,hj⟩ (by simpa [liftEdges,hi,hj] using hE)
    · simp only [dif_pos hi,dif_neg hj]
      exact Nat.lt_succ_of_le (Finset.le_sup (f:=r) (Finset.mem_univ (⟨i,hi⟩ : Del v)))
  · simp [liftEdges,hi] at hE

lemma lift_sink (E : Edges V) (v : V) (H : Edges (Del v)) : Sink (liftEdges E v H) v := by
  simp [Sink,liftEdges]

lemma lift_skel {E : Edges V} (hE : DAG E) {v : V} {H : Edges (Del v)}
    (h : Skel H = restrict (Skel E) v) : Skel (liftEdges E v H) = Skel E := by
  funext i j
  by_cases hi : i ≠ v <;> by_cases hj : j ≠ v
  · simpa [liftEdges,Skel,restrict,hi,hj] using congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩
  · have he : j=v := not_ne_iff.mp hj
    simp [Skel,liftEdges,hi,he]
  · have he : i=v := not_ne_iff.mp hi
    simp [Skel,liftEdges,hj,he,or_comm]
  · have hei : i=v := not_ne_iff.mp hi
    have hej : j=v := not_ne_iff.mp hj
    obtain ⟨r,hr⟩ := hE
    have hLoop : ¬ E v v := fun h => (Nat.lt_irrefl _) (hr _ _ h)
    simp [hei,hej,Skel,liftEdges,hLoop]

noncomputable def liftImset (E : Edges V) (v : V) :
    (Set (Del v) → ℝ) →ᵃ[ℝ] (Set V → ℝ) :=
  let l : (Set (Del v) → ℝ) →ₗ[ℝ] (Set V → ℝ) :=
    { toFun := fun x S => if v ∈ S then 0 else x (Subtype.val ⁻¹' S)
      map_add' := by intros; funext S; by_cases h : v ∈ S <;> simp [h]
      map_smul' := by intros; funext S; by_cases h : v ∈ S <;> simp [h] }
  l.toAffineMap + AffineMap.const ℝ _ (fun S => if v ∈ S then imset (makeSink E v) S else 0)

lemma lift_value (E : Edges V) (v : V) (x : Set (Del v) → ℝ) (S : Set V) :
    liftImset E v x S = if v ∈ S then imset (makeSink E v) S else x (Subtype.val ⁻¹' S) := by
  unfold liftImset
  by_cases hv : v ∈ S <;> simp [hv]

lemma lift_injective (E : Edges V) (v : V) : Function.Injective (liftImset E v) := by
  intro x y h
  funext S
  have hv : v ∉ Subtype.val '' S := by rintro ⟨i,_,hi⟩; exact i.property hi
  have hh := congrFun h (Subtype.val '' S)
  simpa [lift_value,hv,Set.preimage_image_eq _ Subtype.val_injective] using hh

lemma restrict_imset (E : Edges V) {v : V} {S : Set V} (hv : v ∉ S) :
    imset (restrict E v) (Subtype.val ⁻¹' S) = imset E S := by
  have h : (∃ j, Witness (restrict E v) (Subtype.val ⁻¹' S) j) ↔ ∃ j, Witness E S j := by
    constructor
    · rintro ⟨j,hj,h⟩
      exact ⟨j,hj,fun i hi hij => h ⟨i,ne_of_mem_of_not_mem hi hv⟩ hi (fun he => hij (congrArg Subtype.val he))⟩
    · rintro ⟨j,hj,h⟩
      exact ⟨⟨j,ne_of_mem_of_not_mem hj hv⟩,hj,fun i hi hij => h i hi (fun he => hij (Subtype.ext he))⟩
  simp only [imset,h]

lemma restrict_lift (E : Edges V) (v : V) (H : Edges (Del v)) :
    restrict (liftEdges E v H) v = H := by
  funext i j
  simp [restrict,liftEdges,i.property,j.property]

end SinkEdge

namespace SinkEdge
open Set Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma lift_imset_eq {E : Edges V} (hE : DAG E) {v : V} {H : Edges (Del v)}
    (h : Skel H = restrict (Skel E) v) :
    liftImset E v (imset H) = imset (liftEdges E v H) := by
  funext S
  rw [lift_value]
  split_ifs with hv
  · exact sink_imsets_on ((makeSink_skel hE v).trans (lift_skel hE h).symm)
      (makeSink_is_sink E v) (lift_sink E v H) hv
  · rw [← restrict_imset (liftEdges E v H) hv, restrict_lift]

lemma lift_restrict_imset {E F : Edges V} {v : V}
    (hF : BinaryEdge.Matches {S : Set V | v ∈ S} (imset (makeSink E v)) (imset F)) :
    liftImset E v (imset (restrict F v)) = imset F := by
  funext S
  rw [lift_value]
  split_ifs with hv
  · exact (hF S hv).symm
  · exact restrict_imset F hv

lemma lift_cim_eq_face {E : Edges V} (hE : DAG E) (v : V) :
    liftImset E v '' cim (restrict (Skel E) v) = convexHull ℝ
      ({x | ∃ H : Edges V, DAG H ∧ Skel H = Skel E ∧ x = imset H} ∩
        {x | BinaryEdge.Matches {S : Set V | v ∈ S} (imset (makeSink E v)) x}) := by
  unfold cim
  rw [AffineMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨H,hD,hS,rfl⟩,rfl⟩
    rw [lift_imset_eq hE hS]
    exact ⟨⟨_,lift_dag hD,lift_skel hE hS,rfl⟩,fun S h => sink_imsets_on
      ((lift_skel hE hS).trans (makeSink_skel hE v).symm)
      (lift_sink E v H) (makeSink_is_sink E v) h⟩
  · rintro ⟨⟨F,hD,hS,rfl⟩,hM⟩
    refine ⟨imset (restrict F v),⟨_,restrict_dag v hD,?_,rfl⟩,lift_restrict_imset hM⟩
    exact congrArg (fun G => restrict G v) hS

theorem lift_cim_isExtreme {E : Edges V} (hE : DAG E) (v : V) :
    IsExtreme ℝ (cim (Skel E)) (liftImset E v '' cim (restrict (Skel E) v)) := by
  rw [lift_cim_eq_face hE v]
  exact BinaryEdge.fixed_coordinates_face
    (P := {x | ∃ H : Edges V, DAG H ∧ Skel H = Skel E ∧ x = imset H})
    (by rintro x ⟨H,_,_,rfl⟩; exact binary H) _ (binary (makeSink E v))

end SinkEdge
#print axioms SinkEdge.lift_cim_isExtreme

namespace SinkEdge
open Set Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

lemma affine_edge {U W : Type*} {P : Set (U → ℝ)} {Q : Set (W → ℝ)}
    (f : (U → ℝ) →ᵃ[ℝ] (W → ℝ)) (hf : Function.Injective f)
    (hFace : IsExtreme ℝ Q (f '' P)) {x y : U → ℝ}
    (hEdge : IsExtreme ℝ P (segment ℝ x y)) :
    IsExtreme ℝ Q (segment ℝ (f x) (f y)) := by
  apply hFace.trans
  rw [←image_segment ℝ f]
  refine ⟨Set.image_mono hEdge.subset,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ hz
  rw [← image_openSegment ℝ f] at hz
  obtain ⟨d,hd,he⟩ := hz
  exact ⟨a,hEdge.left_mem_of_mem_openSegment ha hb hc (hf he ▸ hd),rfl⟩

inductive WalkLE {X : Type*} (P : Set (X → ℝ)) : ℕ → (X → ℝ) → (X → ℝ) → Prop
  | nil (n x) : WalkLE P n x x
  | cons {k x y z} : x ≠ y → IsExtreme ℝ P (segment ℝ x y) →
      WalkLE P k y z → WalkLE P (k+1) x z

lemma WalkLE.weaken {X : Type*} {P : Set (X → ℝ)} {n : ℕ} {x y : X → ℝ}
    (h : WalkLE P n x y) : WalkLE P (n+1) x y := by
  induction h with
  | nil n x => exact .nil _ x
  | cons hn he _ ih => exact .cons hn he ih

lemma WalkLE.lift {U W : Type*} {P : Set (U → ℝ)} {Q : Set (W → ℝ)}
    (f : (U → ℝ) →ᵃ[ℝ] (W → ℝ)) (hf : Function.Injective f)
    (hFace : IsExtreme ℝ Q (f '' P)) {n : ℕ} {x y : U → ℝ}
    (h : WalkLE P n x y) :
    WalkLE Q n (f x) (f y) := by
  induction h with
  | nil n x => exact .nil n (f x)
  | cons hn he _ ih => exact .cons (fun h => hn (hf h)) (affine_edge f hf hFace he) ih

lemma imset_of_small {E F : Edges V} (hcard : Fintype.card V ≤ 2) (hs : Skel E = Skel F) :
    imset E = imset F := by
  classical
  funext S
  have dir (A B : Edges V) (hS : Skel A = Skel B)
      (h : ∃ j, Witness A S j) : ∃ j, Witness B S j := by
    obtain ⟨j,hj,hjA⟩ := h
    by_cases hOther : ∃ i ∈ S, i ≠ j
    · obtain ⟨i,hi,hij⟩ := hOther
      have cover (k : V) : k = i ∨ k = j := by
        by_contra hk
        push_neg at hk
        have hh : ({i,j,k} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        have hi' : i ≠ k := Ne.symm hk.1
        have hj' : j ≠ k := Ne.symm hk.2
        simp [hij,hi',hj'] at hh
        omega
      have hb : Skel B i j := by rw [←hS]; exact Or.inl (hjA i hi hij)
      rcases hb with hb|hb
      · exact ⟨j,hj,fun k _ hk => by rcases cover k with rfl|rfl; exact hb; exact (hk rfl).elim⟩
      · exact ⟨i,hi,fun k _ hk => by rcases cover k with rfl|rfl; exact (hk rfl).elim; exact hb⟩
    · exact ⟨j,hj,fun i hi hij => (hOther ⟨i,hi,hij⟩).elim⟩
  simp only [imset, show (∃ j, Witness E S j) ↔ (∃ j, Witness F S j)
    from ⟨dir E F hs,dir F E hs.symm⟩]

lemma has_sink [Nonempty V] {F : Edges V} (h : DAG F) : ∃ v, Sink F v := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  exact ⟨v,fun i hi => (not_lt_of_ge (hv i (Finset.mem_univ i))) (hr v i hi)⟩

lemma del_card (v : V) : Fintype.card (Del v) = Fintype.card V - 1 := by
  simp [Fintype.card_subtype_compl]

def TriangleFree (G : Edges V) : Prop :=
  ∀ v i j, G i v → G j v → i ≠ j → ¬ G i j

theorem triangle_free_walk_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (E F : Edges V), DAG E → DAG F → Skel E = Skel F → TriangleFree (Skel E) →
      WalkLE (cim (Skel E)) (n-2) (imset E) (imset F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hCard E F hE hF hEq hTri
    by_cases hn : n ≤ 2
    · rw [imset_of_small (hCard.trans_le hn) hEq]
      exact .nil _ _
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,hSink⟩ := has_sink hF
    let H := makeSink E v
    have hH := makeSink_dag hE v
    have hSk := makeSink_skel hE v
    have hDel : Fintype.card (Del v) = n-1 := (del_card v).trans (congrArg (·-1) hCard)
    have hRest : Skel (restrict H v) = Skel (restrict F v) :=
      congrArg (fun G => restrict G v) (hSk.trans hEq)
    have hRestE : Skel (restrict H v) = restrict (Skel E) v :=
      congrArg (fun G => restrict G v) hSk
    have hTri' : TriangleFree (Skel (restrict H v)) := by
      rw [hRestE]
      intro w i j hi hj hne
      exact hTri w i j hi hj (fun he => hne (Subtype.ext he))
    have hp := ih (n-1) (by omega) (Del v) hDel
      (restrict H v) (restrict F v) (restrict_dag v hH) (restrict_dag v hF) hRest hTri'
    rw [hRestE] at hp
    have hp' := hp.lift (liftImset E v) (lift_injective E v) (lift_cim_isExtreme hE v)
    have ha : liftImset E v (imset (restrict H v)) = imset H :=
      lift_restrict_imset (fun _ _ => rfl)
    have hb : liftImset E v (imset (restrict F v)) = imset F :=
      lift_restrict_imset (fun S h => sink_imsets_on (hEq.symm.trans hSk.symm)
        hSink (makeSink_is_sink E v) h)
    rw [ha,hb] at hp'
    have hNat : n-1-2+1 = n-2 := by omega
    rw [←hNat]
    rcases all_triangle_free_sink_moves hE v (hTri v) with he|he
    · rw [he]
      exact hp'.weaken
    · by_cases heq : imset E = imset H
      · rw [heq]
        exact hp'.weaken
      exact .cons heq he hp'

theorem triangle_free_diameter_le {E F : Edges V} (hE : DAG E) (hF : DAG F)
    (hEq : Skel E = Skel F) (hTri : TriangleFree (Skel E)) :
    WalkLE (cim (Skel E)) (Fintype.card V-2) (imset E) (imset F) :=
  triangle_free_walk_aux _ V rfl E F hE hF hEq hTri

end SinkEdge
#print axioms SinkEdge.triangle_free_diameter_le

namespace SinkEdge
open Set
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The walk bound holds for every pair of polytope vertices, not only named representatives. -/
theorem triangle_free_polytope_walk {G : Edges V} (hTri : TriangleFree G)
    {x y : Set V → ℝ} (hx : x ∈ (cim G).extremePoints ℝ)
    (hy : y ∈ (cim G).extremePoints ℝ) :
    WalkLE (cim G) (Fintype.card V-2) x y := by
  obtain ⟨E,hE,hEG,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨F,hF,hFG,rfl⟩ := extremePoints_convexHull_subset hy
  rw [←hEG] at hTri ⊢
  exact triangle_free_diameter_le hE hF (hEG.trans hFG.symm) hTri
end SinkEdge
#print axioms SinkEdge.triangle_free_polytope_walk
namespace SinkEdge
open Set Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma skel_symm {E : Edges V} {i j : V} : Skel E i j → Skel E j i := Or.symm

lemma no_loop {E : Edges V} (h : DAG E) (i : V) : ¬ E i i := by
  obtain ⟨r,hr⟩ := h
  exact fun hi => (Nat.lt_irrefl _) (hr _ _ hi)

lemma imset_clique {E : Edges V} (h : DAG E) {S : Set V} (hne : S.Nonempty)
    (hC : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Skel E i j) : imset E S = 1 := by
  obtain ⟨r,hr⟩ := h
  let P := Finset.univ.filter (fun i => i ∈ S)
  have hP (i : V) : i ∈ P ↔ i ∈ S := by simp [P]
  obtain ⟨x,hx⟩ := hne
  obtain ⟨j,hj,hrj⟩ := Finset.exists_max_image P r ⟨x,(hP x).mpr hx⟩
  have hw : Witness E S j := ⟨(hP j).mp hj,fun i hi hij => (hC i hi j ((hP j).mp hj) hij).resolve_right
    (fun he => (not_lt_of_ge (hrj i ((hP i).mpr hi))) (hr _ _ he))⟩
  simp [imset, show ∃ k, Witness E S k from ⟨j,hw⟩]

def NeighborClique (E : Edges V) (v : V) : Prop :=
  ∀ i j, Skel E i v → Skel E j v → i ≠ j → Skel E i j

def UniqueOutside (E : Edges V) (v : V) : Prop :=
  ∀ q i j, q ≠ v → ¬ Skel E q v → Skel E i v → Skel E j v →
    Skel E q i → Skel E q j → i = j

def Active (E : Edges V) (v u : V) : Prop :=
  E v u ∧ ∃ q, q ≠ v ∧ ¬ Skel E q v ∧ E q u

def ParentsPlus (E : Edges V) (a : V) : Set V := {i | i = a ∨ E i a}

lemma outside_coordinate_zero {E : Edges V} (v q : V) {S : Set V}
    (hv : v ∈ S) (hq : q ∈ S) (hqv : q ≠ v) (hn : ¬ Skel E q v) :
    imset (makeSink E v) S = 0 := by
  have he : ¬ ∃ j, Witness (makeSink E v) S j := by
    rintro ⟨j,_,h⟩
    by_cases hj : j = v
    · subst j
      exact hn (by simpa [makeSink,hqv] using h q hq hqv)
    · exact makeSink_is_sink E v j (h v hv (Ne.symm hj))
  simp [imset,he]

lemma agreeing_off {E F : Edges V} {v : V} (h : BinaryEdge.Agree (imset (makeSink E v)) (imset E) (imset F))
    {S : Set V} (hv : v ∉ S) : imset F S = imset E S :=
  (h S (makeSink_off E hv)).trans (makeSink_off E hv)

lemma transfer_triple {E F : Edges V} {v w u q : V}
    (hs : Skel F = Skel E)
    (h : BinaryEdge.Agree (imset (makeSink E v)) (imset E) (imset F))
    (hw : E w u) (hq : E q u) (hwn : w ≠ v) (hun : u ≠ v) (hqn : q ≠ v)
    (hwu : w ≠ u) (hqu : q ≠ u) (hwq : w ≠ q) (hn : ¬ Skel E w q) :
    F w u ∧ F q u := by
  let S : Set V := {w,u,q}
  have hv : v ∉ S := by simp [S,Ne.symm hwn,Ne.symm hun,Ne.symm hqn]
  have he : ∃ j, Witness E S j := by
    refine ⟨u,by simp [S],?_⟩
    intro i hi hiu
    simp [S] at hi
    rcases hi with rfl|rfl|rfl
    · exact hw
    · contradiction
    · exact hq
  have he1 : imset E S = 1 := by simp [imset,he]
  have hf := (agreeing_off h hv).trans he1
  have hf' : ∃ j, Witness F S j := by
    by_contra hh
    simp [imset,hh] at hf
  obtain ⟨j,hj,hW⟩ := hf'
  simp [S] at hj
  rcases hj with rfl|rfl|rfl
  · exact (hn (by rw [←hs]; exact Or.inr (hW q (by simp [S]) (Ne.symm hwq)))).elim
  · exact ⟨hW w (by simp [S]) hwu,hW q (by simp [S]) hqu⟩
  · exact (hn (by rw [←hs]; exact Or.inl (hW w (by simp [S]) hwq))).elim

lemma diff_has_active {E : Edges V} (hE : DAG E) {v : V} (hc : NeighborClique E v)
    {S : Set V} (hDiff : imset (makeSink E v) S ≠ imset E S) :
    ∃ u, Active E v u ∧ Witness E S u ∧ imset (makeSink E v) S = 0 := by
  have hv : v ∈ S := by by_contra hv; exact hDiff (makeSink_off E hv)
  have hq : ∃ q ∈ S, q ≠ v ∧ ¬ Skel E q v := by
    by_contra hNon
    push_neg at hNon
    have hC : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Skel E i j := by
      intro i hi j hj hn
      by_cases hiv : i = v
      · subst i
        exact skel_symm (hNon j hj (Ne.symm hn))
      by_cases hjv : j = v
      · subst j
        exact hNon i hi hn
      exact hc i j (hNon i hi hiv) (hNon j hj hjv) hn
    have hC' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Skel (makeSink E v) i j := by
      rw [makeSink_skel hE v]; exact hC
    exact hDiff ((imset_clique (makeSink_dag hE v) ⟨v,hv⟩ hC').trans
      (imset_clique hE ⟨v,hv⟩ hC).symm)
  obtain ⟨q,hq,hqv,hqn⟩ := hq
  have hy0 := outside_coordinate_zero v q hv hq hqv hqn
  have he : ∃ u, Witness E S u := by
    by_contra hh
    exact hDiff (by simpa [imset,hh] using hy0)
  obtain ⟨u,hW⟩ := he
  have huv : u ≠ v := by
    rintro rfl
    exact hqn (Or.inl (hW.2 q hq hqv))
  have hqu : q ≠ u := by
    rintro rfl
    exact hqn (Or.inr (hW.2 v hv (Ne.symm hqv)))
  exact ⟨u,⟨hW.2 v hv (Ne.symm huv),q,hqv,hqn,hW.2 q hq hqu⟩,hW,hy0⟩
end SinkEdge

namespace SinkEdge
open Set Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma witness_unique_outside {E F : Edges V} {v q a j : V} {S : Set V}
    (hs : Skel F = Skel E) (ho : UniqueOutside E v)
    (hqv : q ≠ v) (hqn : ¬ Skel E q v)
    (ha : Skel E a v) (hqa : Skel E q a)
    (hv : v ∈ S) (hq : q ∈ S) (hw : Witness F S j) : j = a := by
  have hjv : j ≠ v := by
    rintro rfl
    exact hqn (by rw [←hs]; exact Or.inl (hw.2 q hq hqv))
  have hjq : j ≠ q := by
    rintro rfl
    exact hqn (by rw [←hs]; exact Or.inr (hw.2 v hv (Ne.symm hqv)))
  apply ho q j a hqv hqn _ ha _ hqa
  · rw [←hs]
    exact Or.inr (hw.2 v hv (Ne.symm hjv))
  · rw [←hs]
    exact Or.inl (hw.2 q hq (Ne.symm hjq))

lemma preserve_active_parents {E F : Edges V} (hE : DAG E) (hF : DAG F) {v a : V}
    (hs : Skel F = Skel E) (hc : NeighborClique E v) (ho : UniqueOutside E v)
    (hAg : BinaryEdge.Agree (imset (makeSink E v)) (imset E) (imset F))
    (hA : Active E v a) (hAv : F v a)
    {r : V → ℕ} (hr : ∀ i j, E i j → r i < r j)
    (hMin : ∀ u, Active E v u → r a ≤ r u)
    {u : V} (hU : Active E v u) (hau : a ≠ u) :
    ∀ i, E i u → F i u := by
  obtain ⟨q,hqv,hqN,hqu⟩ := hU.2
  have hNv : Skel E u v := Or.inr hU.1
  have hNa : Skel E a v := Or.inr hA.1
  have huv : u ≠ v := fun he => no_loop hE v (he ▸ hU.1)
  have hav : a ≠ v := fun he => no_loop hE v (he ▸ hA.1)
  have hqu' : q ≠ u := fun he => no_loop hE u (he ▸ hqu)
  have haU : E a u := (hc a u hNa hNv hau).resolve_right
    (fun he => (not_lt_of_ge (hMin u hU)) (hr _ _ he))
  have haq : ¬ Skel E a q := fun he =>
    hau (ho q a u hqv hqN hNa hNv (skel_symm he) (Or.inl hqu))
  have haq' : a ≠ q := fun he => hqN (he ▸ hNa)
  have hFaU := (transfer_triple hs hAg haU hqu hav huv hqv hau hqu' haq' haq).1
  have hFvU : F v u := by
    have h : Skel F u v := by rw [hs]; exact hNv
    apply h.resolve_left
    intro he
    obtain ⟨s,hsr⟩ := hF
    have h1 := hsr _ _ hAv
    have h2 := hsr _ _ hFaU
    have h3 := hsr _ _ he
    omega
  intro i hi
  by_cases hiv : i = v
  · subst i; exact hFvU
  have hiu : i ≠ u := fun he => no_loop hE u (he ▸ hi)
  by_cases hNi : Skel E i v
  · have hiq : ¬ Skel E i q := fun he =>
      hiu (ho q i u hqv hqN hNi hNv (skel_symm he) (Or.inl hqu))
    have hiq' : i ≠ q := fun he => hqN (he ▸ hNi)
    exact (transfer_triple hs hAg hi hqu hiv huv hqv hiu hqu' hiq' hiq).1
  · have hai : ¬ Skel E a i := fun he =>
      hau (ho i a u hiv hNi hNa hNv (skel_symm he) (Or.inl hi))
    have hai' : a ≠ i := fun he => hNi (he ▸ hNa)
    exact (transfer_triple hs hAg haU hi hav huv hiv hau hiu hai' hai).2

theorem simplicial_sink_edge {E : Edges V} (hE : DAG E) (v : V)
    (hc : NeighborClique E v) (ho : UniqueOutside E v)
    (hne : imset E ≠ imset (makeSink E v)) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  obtain ⟨S,hS⟩ : ∃ S, imset (makeSink E v) S ≠ imset E S := by
    by_contra hh
    push_neg at hh
    exact hne (funext fun S => (hh S).symm)
  obtain ⟨u,hu,_,_⟩ := diff_has_active hE hc hS
  obtain ⟨r,hr⟩ := hE
  let A := Finset.univ.filter (fun i => Active E v i)
  have hA (i : V) : i ∈ A ↔ Active E v i := by simp [A]
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image A r ⟨u,(hA u).mpr hu⟩
  have haA := (hA a).mp ha
  obtain ⟨q,hqv,hqN,hqa⟩ := haA.2
  let T := ParentsPlus E a
  have inV : v ∈ T := Or.inr haA.1
  have inQ : q ∈ T := Or.inr hqa
  have y0 : imset (makeSink E v) T = 0 := outside_coordinate_zero v q inV inQ hqv hqN
  have e1 : imset E T = 1 := by
    have hw : Witness E T a := ⟨Or.inl rfl,fun i hi hn => hi.resolve_left hn⟩
    simp [imset,show ∃ j, Witness E T j from ⟨a,hw⟩]
  rw [segment_symm]
  apply BinaryEdge.edge_of_unique_coordinate
    (P := {x | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧ x = imset F})
    (show imset (makeSink E v) ∈ _ from ⟨_,makeSink_dag ⟨r,hr⟩ v,makeSink_skel ⟨r,hr⟩ v,rfl⟩)
    (show imset E ∈ _ from ⟨E,⟨r,hr⟩,rfl,rfl⟩)
    (by rintro _ ⟨F,_,_,rfl⟩; exact binary F) T y0 e1
  rintro _ ⟨F,hF,hs,rfl⟩ hAg hT
  have hw : ∃ j, Witness F T j := by
    by_contra hh
    simp [imset,hh] at hT
  obtain ⟨j,hW⟩ := hw
  have heq := witness_unique_outside hs ho hqv hqN (Or.inr haA.1) (Or.inl hqa) inV inQ hW
  subst j
  have hPar (i : V) (hi : E i a) : F i a :=
    hW.2 i (Or.inr hi) (fun he => no_loop ⟨r,hr⟩ a (he ▸ hi))
  funext R
  by_cases hEq : imset (makeSink E v) R = imset E R
  · exact (hAg R hEq).trans hEq
  obtain ⟨w,hw,hW',_⟩ := diff_has_active ⟨r,hr⟩ hc hEq
  have hPw : ∀ i, E i w → F i w := by
    by_cases haw : a = w
    · subst w; exact hPar
    exact preserve_active_parents ⟨r,hr⟩ hF hs hc ho hAg haA (hPar v haA.1)
      hr (fun i hi => hmin i ((hA i).mpr hi)) hw haw
  have hWf : Witness F R w := ⟨hW'.1,fun i hi hn => hPw i (hW'.2 i hi hn)⟩
  simp [imset,show ∃ i, Witness F R i from ⟨w,hWf⟩,
    show ∃ i, Witness E R i from ⟨w,hW'⟩]
end SinkEdge
#print axioms SinkEdge.simplicial_sink_edge

namespace SinkEdge
open Set Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Neighborhood adjacency is transitive between distinct endpoints. On a
simple undirected skeleton this exactly excludes the induced diamond. -/
def DiamondFree (G : Edges V) : Prop :=
  ∀ v i j k, G i v → G j v → G k v → i ≠ k → G i j → G j k → G i k

lemma diamond_unique_outside {E : Edges V} (hD : DiamondFree (Skel E)) (v : V)
    (hc : NeighborClique E v) : UniqueOutside E v := by
  intro q i j hqv hqN hi hj hqi hqj
  by_contra hne
  exact hqN (hD i q j v hqi (hc j i hj hi (Ne.symm hne)) (skel_symm hi) hqv hqj hj)

theorem all_diamond_free_sink_moves {E : Edges V} (hE : DAG E) (v : V)
    (hD : DiamondFree (Skel E)) :
    imset E = imset (makeSink E v) ∨
      IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  by_cases hn : imset E = imset (makeSink E v)
  · exact Or.inl hn
  right
  by_cases hc : NeighborClique E v
  · exact simplicial_sink_edge hE v hc (diamond_unique_outside hD v hc) hn
  apply forced_sink_edge hE v _ hn
  intro a ha hU
  by_contra hav
  have hav' : Skel E a v := ha.resolve_left hav
  apply hc
  intro i j hi hj hij
  by_cases hia : i = a
  · subst i
    exact skel_symm (hU j (Or.inr hj) hij.symm)
  by_cases hja : j = a
  · subst j
    exact hU i (Or.inr hi) hij
  exact hD v i a j hi hav' hj hij
    (hU i (Or.inr hi) hia) (skel_symm (hU j (Or.inr hj) hja))

end SinkEdge
#print axioms SinkEdge.all_diamond_free_sink_moves

namespace SinkEdge
open Set Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
theorem diamond_free_walk_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (E F : Edges V), DAG E → DAG F → Skel E = Skel F → DiamondFree (Skel E) →
      WalkLE (cim (Skel E)) (n-2) (imset E) (imset F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hCard E F hE hF hEq hDia
    by_cases hn : n ≤ 2
    · rw [imset_of_small (hCard.trans_le hn) hEq]
      exact .nil _ _
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,hSink⟩ := has_sink hF
    let H := makeSink E v
    have hH := makeSink_dag hE v
    have hSk := makeSink_skel hE v
    have hDel : Fintype.card (Del v) = n-1 := (del_card v).trans (congrArg (·-1) hCard)
    have hRest : Skel (restrict H v) = Skel (restrict F v) :=
      congrArg (fun G => restrict G v) (hSk.trans hEq)
    have hRestE : Skel (restrict H v) = restrict (Skel E) v :=
      congrArg (fun G => restrict G v) hSk
    have hDia' : DiamondFree (Skel (restrict H v)) := by
      rw [hRestE]
      intro w i j k hi hj hk hne hij hjk
      exact hDia w i j k hi hj hk (fun he => hne (Subtype.ext he)) hij hjk
    have hp := ih (n-1) (by omega) (Del v) hDel
      (restrict H v) (restrict F v) (restrict_dag v hH) (restrict_dag v hF) hRest hDia'
    rw [hRestE] at hp
    have hp' := hp.lift (liftImset E v) (lift_injective E v) (lift_cim_isExtreme hE v)
    have ha : liftImset E v (imset (restrict H v)) = imset H :=
      lift_restrict_imset (fun _ _ => rfl)
    have hb : liftImset E v (imset (restrict F v)) = imset F :=
      lift_restrict_imset (fun S h => sink_imsets_on (hEq.symm.trans hSk.symm)
        hSink (makeSink_is_sink E v) h)
    rw [ha,hb] at hp'
    have hNat : n-1-2+1 = n-2 := by omega
    rw [←hNat]
    rcases all_diamond_free_sink_moves hE v hDia with he|he
    · rw [he]
      exact hp'.weaken
    · by_cases heq : imset E = imset H
      · rw [heq]
        exact hp'.weaken
      exact .cons heq he hp'

theorem diamond_free_diameter_le {E F : Edges V} (hE : DAG E) (hF : DAG F)
    (hEq : Skel E = Skel F) (hDia : DiamondFree (Skel E)) :
    WalkLE (cim (Skel E)) (Fintype.card V-2) (imset E) (imset F) :=
  diamond_free_walk_aux _ V rfl E F hE hF hEq hDia

end SinkEdge
#print axioms SinkEdge.diamond_free_diameter_le

namespace SinkEdge
open Set
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The walk bound holds for every pair of polytope vertices, not only named representatives. -/
theorem diamond_free_polytope_walk {G : Edges V} (hDia : DiamondFree G)
    {x y : Set V → ℝ} (hx : x ∈ (cim G).extremePoints ℝ)
    (hy : y ∈ (cim G).extremePoints ℝ) :
    WalkLE (cim G) (Fintype.card V-2) x y := by
  obtain ⟨E,hE,hEG,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨F,hF,hFG,rfl⟩ := extremePoints_convexHull_subset hy
  rw [←hEG] at hDia ⊢
  exact diamond_free_diameter_le hE hF (hEG.trans hFG.symm) hDia
end SinkEdge
#print axioms SinkEdge.diamond_free_polytope_walk

namespace SinkEdge
variable {V : Type*}

/-- Explicit induced K4 minus the i--k edge on four distinct vertices. -/
def HasInducedDiamond (G : Edges V) : Prop :=
  ∃ v i j k, i ≠ v ∧ j ≠ v ∧ k ≠ v ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    G i v ∧ G j v ∧ G k v ∧ G i j ∧ G j k ∧ ¬ G i k

theorem diamond_free_iff_no_induced_diamond {G : Edges V} (h : ∀ x, ¬ G x x) :
    DiamondFree G ↔ ¬ HasInducedDiamond G := by
  constructor
  · rintro hd ⟨v,i,j,k,_,_,_,_,_,hne,hi,hj,hk,hij,hjk,hn⟩
    exact hn (hd v i j k hi hj hk hne hij hjk)
  · intro hd v i j k hi hj hk hne hij hjk
    by_contra hn
    exact hd ⟨v,i,j,k,fun he => h v (he ▸ hi),fun he => h v (he ▸ hj),
      fun he => h v (he ▸ hk),fun he => h j (he ▸ hij),fun he => h k (he ▸ hjk),
      hne,hi,hj,hk,hij,hjk,hn⟩

variable [Fintype V] [DecidableEq V]
theorem induced_diamond_free_polytope_walk {G : Edges V}
    (hG : ∀ i, ¬ G i i) (hD : ¬ HasInducedDiamond G)
    {x y : Set V → ℝ} (hx : x ∈ (cim G).extremePoints ℝ)
    (hy : y ∈ (cim G).extremePoints ℝ) :
    WalkLE (cim G) (Fintype.card V-2) x y :=
  diamond_free_polytope_walk ((diamond_free_iff_no_induced_diamond hG).2 hD) hx hy
end SinkEdge
#print axioms SinkEdge.induced_diamond_free_polytope_walk

namespace SinkEdge
open Set Classical
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each pair is the original direction of a genuinely reversed off-star edge. -/
noncomputable def OffStarReversals (E H : Edges V) (v : V) : Finset (V × V) :=
  Finset.univ.filter fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ E p.1 p.2 ∧ H p.2 p.1

/-- Count the forced reversals when a,b are swapped and each of the other
clique vertices formerly between them must move to one side of that pair. -/
theorem count_between_reversals {E H : Edges V} {v a b : V} (W : Finset V)
    (ha : a ≠ v) (hb : b ≠ v) (hna : a ∉ W) (hnb : b ∉ W) (hv : v ∉ W)
    (eab : E a b) (hba : H b a)
    (hmid : ∀ w ∈ W, E a w ∧ E w b)
    (hrev : ∀ w ∈ W, H w a ∨ H b w) :
    W.card+1 ≤ (OffStarReversals E H v).card := by
  classical
  let f (w : V) : V × V := if w = b then (a,b) else if H w a then (a,w) else (w,b)
  have hIn : (insert b W).image f ⊆ OffStarReversals E H v := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_insert] at hw
    by_cases hwb : w = b
    · subst w
      simp [f,OffStarReversals,ha,hb,eab,hba]
    have hW := hw.resolve_left hwb
    have hwv : w ≠ v := fun he => hv (he ▸ hW)
    obtain ⟨hew,hwe⟩ := hmid w hW
    by_cases hh : H w a
    · simp [f,hwb,hh,OffStarReversals,ha,hwv,hew]
    · simp [f,hwb,hh,OffStarReversals,hwv,hb,hwe,(hrev w hW).resolve_left hh]
  have hInject : Set.InjOn f (↑(insert b W) : Set V) := by
    intro w hw t ht he
    have wW : w ≠ b → w ∈ W := fun h => (Finset.mem_insert.mp hw).resolve_left h
    have tW : t ≠ b → t ∈ W := fun h => (Finset.mem_insert.mp ht).resolve_left h
    by_cases hwb : w=b <;> by_cases htb : t=b
    · exact hwb.trans htb.symm
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      by_cases hh : H t a
      · exact hwb.trans (by simpa only [f,hwb,if_true,htb,if_false,if_pos hh] using h2)
      · have hat : a = t := by
          simpa only [f,hwb,if_true,htb,if_false,if_neg hh] using h1
        exact (hna (hat.symm ▸ tW htb)).elim
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      by_cases hh : H w a
      · exact (by simpa only [f,hwb,if_false,htb,if_true,if_pos hh] using h2 : w = b).trans htb.symm
      · have hwa : w = a := by
          simpa only [f,hwb,if_false,htb,if_true,if_neg hh] using h1
        exact (hna (hwa ▸ wW hwb)).elim
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      by_cases hh : H w a <;> by_cases hh' : H t a
      · simpa only [f,hwb,htb,if_false,if_pos hh,if_pos hh'] using h2
      · have hat : a = t := by
          simpa only [f,hwb,htb,if_false,if_pos hh,if_neg hh'] using h1
        exact (hna (hat.symm ▸ tW htb)).elim
      · have hwa : w = a := by
          simpa only [f,hwb,htb,if_false,if_neg hh,if_pos hh'] using h1
        exact (hna (hwa ▸ wW hwb)).elim
      · simpa only [f,hwb,htb,if_false,if_neg hh,if_neg hh'] using h1
  have hc := Finset.card_le_card hIn
  rwa [Finset.card_image_of_injOn hInject, Finset.card_insert_of_notMem hnb] at hc

lemma outside_triple_preserves {E H : Edges V} {a b w : V} (hDag : DAG H)
    (hwb : Skel E w b) (hwa : Skel E w a) (hSk : Skel H = Skel E) (hba : H b a) :
    H w a ∨ H b w := by
  by_cases hwa' : H w a
  · exact Or.inl hwa'
  right
  have haw : H a w := (show Skel H w a by rw [hSk]; exact hwa).resolve_left hwa'
  apply (show Skel H w b by rw [hSk]; exact hwb).resolve_left
  intro hwb'
  obtain ⟨r,hr⟩ := hDag
  have h1 := hr _ _ haw
  have h2 := hr _ _ hwb'
  have h3 := hr _ _ hba
  omega

end SinkEdge
#print axioms SinkEdge.count_between_reversals

namespace SinkEdge
open Set
variable {ι : Type*}

/-- Exact midpoint certificate for a nonedge. -/
theorem rhombus_nonedge {P : Set (ι → ℝ)} {x y z w : ι → ℝ}
    (hz : z ∈ P) (hw : w ∈ P) (heq : x+y=z+w) (hOut : z ∉ segment ℝ x y) :
    ¬ IsExtreme ℝ (convexHull ℝ P) (segment ℝ x y) := by
  intro h
  let c : ℝ := 1/2
  have hc : 0 < c := by norm_num [c]
  have hcc : c+c = 1 := by norm_num [c]
  have ha : c • x+c • y ∈ segment ℝ x y := ⟨c,c,hc.le,hc.le,hcc,rfl⟩
  have hb : c • x+c • y ∈ openSegment ℝ z w :=
    ⟨c,c,hc,hc,hcc,by rw [←smul_add,←smul_add,heq]⟩
  exact hOut (h.left_mem_of_mem_openSegment (subset_convexHull _ _ hz) (subset_convexHull _ _ hw) ha hb)

end SinkEdge
#print axioms SinkEdge.rhombus_nonedge

namespace SinkEdge
open Set Classical
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma positive_witness {E : Edges V} {S : Set V} (h : imset E S = 1) :
    ∃ j, Witness E S j := by
  by_contra hn
  simp [imset,hn] at h

lemma witness_positive {E : Edges V} {S : Set V} {j : V} (h : Witness E S j) :
    imset E S = 1 := by
  simp [imset,show ∃ i, Witness E S i from ⟨j,h⟩]

lemma collider_forces {E : Edges V} {i j k : V}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hn : ¬ Skel E i k) (h : imset E ({i,j,k} : Set V) = 1) :
    E i j ∧ E k j := by
  obtain ⟨u,hu,hW⟩ := positive_witness h
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact (hn (Or.inr (hW k (by simp) (Ne.symm hik)))).elim
  · exact ⟨hW i (by simp) hij,hW k (by simp) hkj⟩
  · exact (hn (Or.inl (hW i (by simp) hik))).elim

lemma collider_positive {E : Edges V} {i j k : V} (hi : E i j) (hk : E k j) :
    imset E ({i,j,k} : Set V) = 1 := by
  apply witness_positive (j := j)
  refine ⟨by simp,?_⟩
  intro u hu hun
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact hi
  · contradiction
  · exact hk

theorem lower_bound_from_coordinates {E H : Edges V} {v q a b : V}
    (W : Finset V) (ha : a ≠ v) (hb : b ≠ v) (hna : a ∉ W) (hnb : b ∉ W) (hv : v ∉ W)
    (hqa : q ≠ a) (hvq : v ≠ q) (hqb : q ≠ b)
    (hqn : ¬ Skel E v q)
    (hWn : ∀ w ∈ W, ¬ Skel E v w)
    (hc1 : imset E ({v,a,q} : Set V) = 1)
    (hc2 : ∀ w ∈ W, imset E ({v,b,w} : Set V) = 1)
    (hc3 : ∀ u ∈ insert b W, imset E ({q,a,u} : Set V) = 0)
    (hG : ∀ u ∈ insert b W, Skel E a u)
    (hEab : a ≠ b) (hSk : Skel H = Skel E) (hD : DAG H)
    (hNb : ¬ Skel H q b) (hSinkCoord : imset H ({q,a,b} : Set V) = 1) :
    W.card+1 ≤ (OffStarReversals E H v).card := by
  have hEq : E q a := (collider_forces ha.symm hqa hvq hqn hc1).2
  have ea (u : V) (hu : u ∈ insert b W) : E a u := by
    apply (hG u hu).resolve_right
    intro heu
    have : (0 : ℝ) = 1 := (hc3 u hu).symm.trans (collider_positive hEq heu)
    exact zero_ne_one this
  have hba : H b a := (collider_forces hqa hEab.symm hqb hNb hSinkCoord).2
  have hwb (w : V) (hw : w ∈ W) : E w b := by
    exact (collider_forces hb.symm (fun he => hnb (he ▸ hw))
      (fun he => hv (he ▸ hw)) (hWn w hw) (hc2 w hw)).2
  refine count_between_reversals W ha hb hna hnb hv (ea b (Finset.mem_insert_self _ _)) hba
    (fun w hw => ⟨ea w (Finset.mem_insert_of_mem hw),hwb w hw⟩) (fun w hw => ?_)
  exact outside_triple_preserves hD (Or.inl (hwb w hw))
    (Or.inr (ea w (Finset.mem_insert_of_mem hw))) hSk hba

end SinkEdge
#print axioms SinkEdge.lower_bound_from_coordinates

namespace SinkEdge
open Set Classical
universe u

/-- The relaxed one-step claim is weaker than the prescribed forced-star move.
An arbitrary same-skeleton sink representative is allowed as the endpoint. -/
def UniversalSinkFaceStep : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (E : Edges V) (v : V), DAG E →
    ∃ H : Edges V, DAG H ∧ Skel H = Skel E ∧ Sink H v ∧
      (imset E = imset H ∨
        IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset H)))

theorem universalSinkFaceStep_walk_aux (hs : UniversalSinkFaceStep.{u}) (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (E F : Edges V), DAG E → DAG F → Skel E = Skel F →
      WalkLE (cim (Skel E)) (n-2) (imset E) (imset F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hCard E F hE hF hEq
    by_cases hn : n ≤ 2
    · rw [imset_of_small (hCard.trans_le hn) hEq]
      exact .nil _ _
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,hSink⟩ := has_sink hF
    obtain ⟨H,hH,hSk,hSH,hstep⟩ := hs V E v hE
    have hDel : Fintype.card (Del v) = n-1 := (del_card v).trans (congrArg (·-1) hCard)
    have hRest : Skel (restrict H v) = Skel (restrict F v) :=
      congrArg (fun G => restrict G v) (hSk.trans hEq)
    have hRestE : Skel (restrict H v) = restrict (Skel E) v :=
      congrArg (fun G => restrict G v) hSk
    have hp := ih (n-1) (by omega) (Del v) hDel
      (restrict H v) (restrict F v) (restrict_dag v hH) (restrict_dag v hF) hRest
    rw [hRestE] at hp
    have hp' := hp.lift (liftImset E v) (lift_injective E v) (lift_cim_isExtreme hE v)
    have ha : liftImset E v (imset (restrict H v)) = imset H :=
      lift_restrict_imset (fun S h => sink_imsets_on (hSk.trans (makeSink_skel hE v).symm)
        hSH (makeSink_is_sink E v) h)
    have hb : liftImset E v (imset (restrict F v)) = imset F :=
      lift_restrict_imset (fun S h => sink_imsets_on (hEq.symm.trans (makeSink_skel hE v).symm)
        hSink (makeSink_is_sink E v) h)
    rw [ha,hb] at hp'
    have hNat : n-1-2+1 = n-2 := by omega
    rw [←hNat]
    rcases hstep with he|he
    · rw [he]
      exact hp'.weaken
    · by_cases heq : imset E = imset H
      · rw [heq]
        exact hp'.weaken
      exact .cons heq he hp'

theorem universalSinkFaceStep_implies_diameterBound (hs : UniversalSinkFaceStep.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : Edges V}
    {x y : Set V → ℝ} (hx : x ∈ (cim G).extremePoints ℝ)
    (hy : y ∈ (cim G).extremePoints ℝ) :
    WalkLE (cim G) (Fintype.card V-2) x y := by
  obtain ⟨E,hE,hEG,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨F,hF,hFG,rfl⟩ := extremePoints_convexHull_subset hy
  rw [←hEG]
  exact universalSinkFaceStep_walk_aux hs _ V rfl E F hE hF (hEG.trans hFG.symm)
end SinkEdge
#print axioms SinkEdge.universalSinkFaceStep_implies_diameterBound

namespace SinkEdge.Sweep
open Set Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type*} [Fintype V] [DecidableEq V]

def Nbr (E : Edges V) (v : V) : Set V := {i | Skel E v i}

def ZeroSet (E : Edges V) (v : V) (S : Set V) : Prop :=
  S ⊆ Nbr E v ∧ S.Nontrivial ∧ imset E S = 0

def R (E : Edges V) (v : V) : Set V := {i | ∃ S, ZeroSet E v S ∧ i ∈ S}

def U (E : Edges V) (v : V) : Set V := Nbr E v \ R E v

lemma witness_restrict {E : Edges V} {S T : Set V} {j : V}
    (hw : Witness E T j) (hs : S ⊆ T) (hj : j ∈ S) : Witness E S j :=
  ⟨hj,fun i hi hn => hw.2 i (hs hi) hn⟩

lemma zero_witness {E : Edges V} {S : Set V} (hz : imset E S = 0) {j : V}
    (h : Witness E S j) : False := zero_ne_one (hz.symm.trans (witness_positive h))

lemma R_nbr {E : Edges V} {v : V} : R E v ⊆ Nbr E v := by
  rintro i ⟨S,hS,hi⟩
  exact hS.1 hi

lemma R_zero (E : Edges V) (v : V) : imset E (R E v) = 0 := by
  apply (binary E _).resolve_right
  intro h
  obtain ⟨j,hj⟩ := positive_witness h
  obtain ⟨S,hS,hjS⟩ := hj.1
  exact zero_witness hS.2.2 (witness_restrict hj (fun i hi => ⟨S,hS,hi⟩) hjS)

lemma insert_nontrivial {S : Set V} (h : S.Nontrivial) (u : V) :
    (insert u S).Nontrivial := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  exact ⟨x,Or.inr hx,y,Or.inr hy,hxy⟩

/-- The zero sets force uniform precedence of R before every remaining neighbor,
in every representative with those same neighborhood coordinates. -/
lemma R_before_U {E H : Edges V} {v r u : V} (hr : r ∈ R E v)
    (hu : u ∈ U E v) (hEq : ∀ S ⊆ Nbr E v, imset H S = imset E S) : H r u := by
  obtain ⟨S,hS,hrS⟩ := hr
  have hSu : insert u S ⊆ Nbr E v := insert_subset hu.1 hS.1
  have hPos : imset E (insert u S) = 1 := (binary E _).resolve_left
    (fun hz => hu.2 ⟨_,⟨hSu,insert_nontrivial hS.2.1 _,hz⟩,by simp⟩)
  have hf := (hEq _ hSu).trans hPos
  obtain ⟨j,hj⟩ := positive_witness hf
  have hju : j = u := by
    rcases hj.1 with hjU | hjS
    · exact hjU
    · exact (zero_witness ((hEq _ hS.1).trans hS.2.2)
        (witness_restrict hj (fun i hi => Or.inr hi) hjS)).elim
  subst j
  exact hj.2 r (Or.inr hrS) (fun h => hu.2 ⟨S,hS,h ▸ hrS⟩)

lemma U_clique {E : Edges V} {v i j : V}
    (hi : i ∈ U E v) (hj : j ∈ U E v) (hne : i ≠ j) : Skel E i j := by
  by_contra h
  have hz : imset E ({i,j} : Set V) = 0 := (binary E _).resolve_right (by
    intro hh
    obtain ⟨w,hw⟩ := positive_witness hh
    have wm : w = i ∨ w = j := by simpa using hw.1
    rcases wm with rfl|rfl
    · exact h (Or.inr (hw.2 j (by simp) hne.symm))
    · exact h (Or.inl (hw.2 i (by simp) hne)))
  have hs : ({i,j} : Set V) ⊆ Nbr E v := insert_subset hi.1 (singleton_subset_iff.mpr hj.1)
  exact hi.2 ⟨_,⟨hs,⟨i,by simp,j,by simp,hne⟩,hz⟩,by simp⟩

lemma nbr_not_self {E : Edges V} (hD : DAG E) (v : V) : v ∉ Nbr E v := by
  intro h
  exact (no_loop hD v) (h.elim id id)

/-- For a subset of the neighbors, adding v gives a positive coordinate
iff it was already positive or every vertex in it points to v. -/
theorem insert_nbr_positive_iff {E : Edges V} (hD : DAG E) {v : V}
    {S : Set V} (hS : S ⊆ Nbr E v) :
    imset E (insert v S) = 1 ↔ imset E S = 1 ∨ ∀ i ∈ S, E i v := by
  have hnv : v ∉ S := fun h => nbr_not_self hD v (hS h)
  constructor
  · intro h
    obtain ⟨w,hw⟩ := positive_witness h
    rcases hw.1 with rfl|hwS
    · exact Or.inr (fun i hi => hw.2 i (Or.inr hi) (fun he => hnv (he ▸ hi)))
    · exact Or.inl (witness_positive (witness_restrict hw (fun i hi => Or.inr hi) hwS))
  · rintro (h|h)
    · obtain ⟨w,hw⟩ := positive_witness h
      rcases hS hw.1 with he|he
      · exact witness_positive ⟨Or.inr hw.1,fun i hi hn => hi.elim
          (fun hiV => hiV.symm ▸ he) (fun hiS => hw.2 i hiS hn)⟩
      · apply witness_positive (j := v)
        refine ⟨by simp,?_⟩
        intro i hi hn
        have hiS := hi.resolve_left hn
        apply (hS hiS).resolve_left
        intro hvi
        by_cases hiw : i = w
        · subst i
          obtain ⟨r,hr⟩ := hD
          exact Nat.lt_asymm (hr _ _ he) (hr _ _ hvi)
        · obtain ⟨r,hr⟩ := hD
          have h1 := hr _ _ (hw.2 i hiS hiw)
          have h2 := hr _ _ he
          have h3 := hr _ _ hvi
          omega
    · exact witness_positive ⟨by simp,fun i hi hn => h i (hi.resolve_left hn)⟩


def Outside (E : Edges V) (v : V) (S : Set V) : Prop :=
  ∃ q ∈ S, q ≠ v ∧ q ∉ Nbr E v

def OffEqual (E H : Edges V) (v : V) : Prop :=
  ∀ i j, i ≠ v → j ≠ v → (E i j ↔ H i j)

def Batch (E H : Edges V) (v : V) : Prop :=
  OffEqual E H v ∧ (∀ i, E i v → H i v) ∧
    (∀ i, H v i → E v i) ∧
    (∀ i, i ∉ R E v → (H v i ↔ E v i)) ∧
    (∀ i ∈ R E v, H i v)

lemma off_coord {E H : Edges V} {v : V} {S : Set V}
    (h : OffEqual E H v) (hv : v ∉ S) : imset H S = imset E S := by
  classical
  unfold imset
  congr 1
  apply propext
  constructor <;> rintro ⟨j,hj,he⟩
  · exact ⟨j,hj,fun i hi hn => (h i j (fun e => hv (e ▸ hi)) (fun e => hv (e ▸ hj))).mpr (he i hi hn)⟩
  · exact ⟨j,hj,fun i hi hn => (h i j (fun e => hv (e ▸ hi)) (fun e => hv (e ▸ hj))).mp (he i hi hn)⟩

lemma all_R_forces_nbr {E H : Edges V} {v : V} (hE : DAG E) (hH : DAG H)
    (hSk : Skel H = Skel E)
    (hBase : ∀ S, v ∉ S → imset H S = imset E S)
    (hr : ∀ i ∈ R E v, H i v)
    {S : Set V} (hv : v ∈ S) (hN : ¬ Outside E v S) : imset H S = 1 := by
  let T := S \ {v}
  have hvT : v ∉ T := by simp [T]
  have hTS : insert v T = S := by
    ext i
    simp only [T,mem_insert_iff,mem_diff,mem_singleton_iff]
    constructor
    · rintro (rfl|h)
      · exact hv
      · exact h.1
    · intro hi
      by_cases he : i = v
      · exact Or.inl he
      · exact Or.inr ⟨hi,he⟩
  have hTE : T ⊆ Nbr E v := fun i hi => by
    by_contra hn
    exact hN ⟨i,hi.1,hi.2,hn⟩
  have hTH : T ⊆ Nbr H v := by simpa only [Nbr,hSk] using hTE
  rw [← hTS]
  apply (insert_nbr_positive_iff hH hTH).mpr
  by_cases hT : T.Nontrivial
  · rcases binary E T with h0|h1
    · exact Or.inr (fun i hi => hr i ⟨T,⟨hTE,hT,h0⟩,hi⟩)
    · exact Or.inl ((hBase _ hvT).trans h1)
  by_cases hn : T.Nonempty
  · apply Or.inl
    apply imset_clique hH hn
    intro i hi j hj hij
    exact (hT ⟨i,hi,j,hj,hij⟩).elim
  · exact Or.inr (fun i hi => (hn ⟨i,hi⟩).elim)

lemma outside_no_v_witness {E H : Edges V} {v : V} {S : Set V}
    (hSk : Skel H = Skel E) (hO : Outside E v S) : ¬ Witness H S v := by
  rintro hv
  obtain ⟨q,hq,hqne,hqN⟩ := hO
  apply hqN
  rw [Nbr,mem_setOf_eq,← hSk]
  exact Or.inr (hv.2 q hq hqne)

lemma agree_nbr {E H F : Edges V} {v : V} (hE : DAG E) (hOff : OffEqual E H v)
    (hAg : BinaryEdge.Agree (imset E) (imset H) (imset F)) :
    ∀ S ⊆ Nbr E v, imset F S = imset E S := by
  intro S hN
  exact hAg S (off_coord hOff (fun hv => nbr_not_self hE v (hN hv))).symm

/-- The part moving v past all of R is an edge when the imset changes. -/
theorem batch_edge {E H : Edges V} {v : V} (hE : DAG E) (hH : DAG H)
    (hSk : Skel H = Skel E) (hB : Batch E H v) (hChild : ∃ i ∈ R E v, E v i) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset H)) := by
  classical
  obtain ⟨hOff,hIn,hOut,hKeep,hR⟩ := hB
  let T := insert v (R E v)
  have hx : imset E T = 0 := by
    apply (binary E T).resolve_right
    intro he
    rcases (insert_nbr_positive_iff hE R_nbr).mp he with hh|hh
    · exact zero_ne_one ((R_zero E v).symm.trans hh)
    · obtain ⟨i,hi,hev⟩ := hChild
      obtain ⟨r,hr⟩ := hE
      exact Nat.lt_asymm (hr _ _ hev) (hr _ _ (hh i hi))
  have hy : imset H T = 1 := witness_positive (j := v) ⟨by simp [T],by
    intro i hi hn
    exact hR i (hi.resolve_left hn)⟩
  unfold cim
  apply BinaryEdge.edge_of_unique_coordinate
    (P := {z | ∃ D : Edges V, DAG D ∧ Skel D = Skel E ∧ z = imset D})
    (show imset E ∈ _ from ⟨E,hE,rfl,rfl⟩)
    (show imset H ∈ _ from ⟨H,hH,hSk,rfl⟩)
    (fun _ ⟨F,_,_,he⟩ => he.symm ▸ binary F) T hx hy
  rintro z ⟨F,hF,hFs,rfl⟩ hAg hFT
  have hBase : ∀ S, v ∉ S → imset F S = imset E S :=
    fun S hv => hAg S (off_coord hOff hv).symm
  have hNR : v ∉ R E v := fun hv => nbr_not_self hE v (R_nbr hv)
  have hF_R0 := (hBase _ hNR).trans (R_zero E v)
  have hF_R : ∀ i ∈ R E v, F i v := by
    have hNS : R E v ⊆ Nbr F v := by simpa only [Nbr,hFs] using (R_nbr (E := E) (v := v))
    rcases (insert_nbr_positive_iff hF hNS).mp hFT with hh|hh
    · exact (zero_ne_one (hF_R0.symm.trans hh)).elim
    · exact hh
  funext S
  by_cases hvS : v ∈ S
  · by_cases hO : Outside E v S
    · have hNoAdd (h : imset H S = 1) : imset E S = 1 := by
        obtain ⟨j,hj⟩ := positive_witness h
        have hjv : j ≠ v := fun he => outside_no_v_witness hSk hO (he ▸ hj)
        apply witness_positive (j := j)
        refine ⟨hj.1,fun i hi hn => ?_⟩
        by_cases he : i = v
        · subst i
          exact hOut _ (hj.2 v hi hn)
        · exact (hOff i j he hjv).mpr (hj.2 i hi hn)
      rcases binary H S with hyS|hyS
      · rcases binary E S with hxS|hxS
        · exact (hAg S (hxS.trans hyS.symm)).trans (hxS.trans hyS.symm)
        · have hLost : ∃ j, Witness E S j ∧ j ∈ R E v := by
            obtain ⟨j,hj⟩ := positive_witness hxS
            have hjv : j ≠ v := fun h => outside_no_v_witness rfl hO (h ▸ hj)
            refine ⟨j,hj,?_⟩
            by_contra hn
            apply zero_witness hyS (j := j)
            refine ⟨hj.1,fun i hi hij => ?_⟩
            by_cases he : i = v
            · subst i
              exact (hKeep j hn).mpr (hj.2 v hi hij)
            · exact (hOff i j he hjv).mp (hj.2 i hi hij)
          obtain ⟨r,hw,hr⟩ := hLost
          refine hyS ▸ (binary F S).resolve_right ?_
          intro hFS
          obtain ⟨j,hj⟩ := positive_witness hFS
          have hjv : j ≠ v := fun he => outside_no_v_witness hFs hO (he ▸ hj)
          have hjN : j ∈ Nbr E v := by
            rw [Nbr,mem_setOf_eq,←hFs]
            exact Or.inl (hj.2 v hvS hjv.symm)
          by_cases hjR : j ∈ R E v
          · obtain ⟨rank,hh⟩ := hF
            exact Nat.lt_asymm (hh _ _ (hF_R j hjR)) (hh _ _ (hj.2 v hvS hjv.symm))
          · have hrj : E r j := R_before_U hr ⟨hjN,hjR⟩ (fun T _ => rfl)
            have hjr : E j r := hw.2 j hj.1 (fun he => hjR (he.symm ▸ hr))
            obtain ⟨rank,hh⟩ := hE
            exact Nat.lt_asymm (hh _ _ hrj) (hh _ _ hjr)
      · exact (hAg S ((hNoAdd hyS).trans hyS.symm)).trans (hNoAdd hyS) |>.trans hyS.symm
    · rw [all_R_forces_nbr hE hF hFs hBase hF_R hvS hO,
        all_R_forces_nbr hE hH hSk (fun _ hv => off_coord hOff hv) hR hvS hO]
  · exact (hBase _ hvS).trans (off_coord hOff hvS).symm


noncomputable def moveBatch (E : Edges V) (v : V) : Edges V := by
  classical
  exact fun i j => if j = v then E i j ∨ (i ∈ R E v ∧ E j i)
    else if i = v then j ∉ R E v ∧ E i j else E i j

lemma moveBatch_skel (E : Edges V) (v : V) : Skel (moveBatch E v) = Skel E := by
  classical
  funext i j
  apply propext
  by_cases hi : i = v <;> by_cases hj : j = v <;> by_cases hr : i ∈ R E v <;>
    by_cases hr' : j ∈ R E v <;> simp [Skel,moveBatch,hi,hj,hr,hr'] <;> tauto

lemma moveBatch_batch {E : Edges V} (hD : DAG E) (v : V) : Batch E (moveBatch E v) v := by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    simp [moveBatch,hi,hj]
  · intro i hi
    simp [moveBatch,hi]
  · intro i hi
    by_cases he : i = v
    · subst i
      simpa [moveBatch,nbr_not_self hD v,show v ∉ R E v from fun hm => nbr_not_self hD v (R_nbr hm)] using hi
    · exact (show i ∉ R E v ∧ E v i by simpa [moveBatch,he] using hi).2
  · intro i hi
    by_cases he : i = v <;> simp [moveBatch,hi,he]
  · intro i hi
    exact (show E i v ∨ E v i from (R_nbr hi).symm).elim
      (fun h => by simp [moveBatch,h])
      (fun h => by simp [moveBatch,hi,h])

theorem moveBatch_dag {E : Edges V} (hD : DAG E) (v : V)
    (hChild : ∃ i ∈ R E v, E v i) : DAG (moveBatch E v) := by
  classical
  obtain ⟨child,hc,hec⟩ := hChild
  obtain ⟨r,hr⟩ := hD
  let Q : Finset V := Finset.univ.filter (fun i => i ∈ R E v)
  have hQ (i : V) : i ∈ Q ↔ i ∈ R E v := by simp [Q]
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image Q r ⟨child,(hQ _).mpr hc⟩
  let s : V → ℕ := fun i => if i = v then 2*r m+1 else 2*r i
  refine ⟨s,fun i j h => ?_⟩
  have hM : m ∈ R E v := (hQ _).mp hm
  by_cases hj : j = v
  · subst j
    have h' : E i v ∨ (i ∈ R E v ∧ E v i) := by simpa [moveBatch] using h
    have hir : i ∈ R E v := by
      rcases h' with hie|hi
      · by_contra hn
        have hU : i ∈ U E v := ⟨Or.inr hie,hn⟩
        have h1 := hr _ _ hie
        have h2 := hr _ _ hec
        have h3 := hr _ _ (R_before_U hc hU (fun _ _ => rfl))
        omega
      · exact hi.1
    have hn : i ≠ v := fun h => nbr_not_self ⟨r,hr⟩ v (R_nbr (h ▸ hir))
    have hLe := hmax i ((hQ i).2 hir)
    simp [s,hn]
    omega
  · by_cases hi : i = v
    · subst i
      obtain ⟨hJ,hE⟩ : j ∉ R E v ∧ E v j := by simpa [moveBatch,hj] using h
      have hU : j ∈ U E v := ⟨Or.inl hE,hJ⟩
      have hlt := hr _ _ (R_before_U hM hU (fun _ _ => rfl))
      simp [s,hj]
      omega
    · have hE : E i j := by simpa [moveBatch,hi,hj] using h
      have hlt := hr _ _ hE
      simp [s,hi,hj]
      omega

theorem moveBatch_genuine_edge {E : Edges V} (hD : DAG E) (v : V)
    (hChild : ∃ i ∈ R E v, E v i) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (moveBatch E v))) :=
  batch_edge hD (moveBatch_dag hD v hChild) (moveBatch_skel E v)
    (moveBatch_batch hD v) hChild


/-- If all exterior collider centers belong to R, then the prescribed sink
move, rather than just the batch, leaves the imset unchanged or is one edge. -/
theorem all_active_in_R_sink_edge {E : Edges V} (hD : DAG E) (v : V)
    (hA : ∀ i, Active E v i → i ∈ R E v) :
    imset E = imset (makeSink E v) ∨
      IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  classical
  have hMSk := makeSink_skel hD v
  have hMD := makeSink_dag hD v
  have hMR : ∀ i ∈ R E v, makeSink E v i v := by
    intro i hi
    have hn : i ≠ v := fun h => nbr_not_self hD v (R_nbr (h ▸ hi))
    simp [makeSink,hn,show Skel E i v from (R_nbr hi).symm]
  have eq_sink (F : Edges V) (hf : DAG F) (hs : Skel F = Skel E)
      (ho : OffEqual E F v) (hr : ∀ i ∈ R E v, F i v)
      (hv : ∀ i, F v i → E v i) :
      imset F = imset (makeSink E v) := by
    funext S
    by_cases hm : v ∈ S
    · by_cases hO : Outside E v S
      · obtain ⟨q,hq,hqn,hqN⟩ := hO
        have hN : ¬ Skel E q v := fun he => hqN he.symm
        rw [outside_coordinate_zero v q hm hq hqn hN]
        apply (binary F S).resolve_right
        intro h
        obtain ⟨u,hu⟩ := positive_witness h
        have huv : u ≠ v := fun he => outside_no_v_witness hs ⟨q,hq,hqn,hqN⟩ (he ▸ hu)
        have hqu : q ≠ u := by
          intro he
          apply hqN
          exact Or.inl (he.symm ▸ (hv u (hu.2 v hm huv.symm)))
        have hu1 := hu.2 v hm huv.symm
        have hu2 := hv u hu1
        have hu3 := (ho q u hqn huv).mpr (hu.2 q hq hqu)
        have huR := hA u ⟨hu2,q,hqn,hN,hu3⟩
        obtain ⟨r,hRank⟩ := hf
        exact Nat.lt_asymm (hRank _ _ hu1) (hRank _ _ (hr u huR))
      · rw [all_R_forces_nbr hD hf hs (fun _ hn => off_coord ho hn) hr hm hO,
          all_R_forces_nbr hD hMD hMSk (fun _ hn => makeSink_off E hn) hMR hm hO]
    · exact (off_coord ho hm).trans (makeSink_off E hm).symm
  by_cases hCh : ∃ i ∈ R E v, E v i
  · right
    have hb := moveBatch_batch hD v
    have he := eq_sink (moveBatch E v) (moveBatch_dag hD v hCh)
      (moveBatch_skel E v) hb.1 hb.2.2.2.2 hb.2.2.1
    rw [←he]
    exact moveBatch_genuine_edge hD v hCh
  · left
    apply eq_sink E hD rfl (fun _ _ _ _ => Iff.rfl) ?_ (fun _ h => h)
    intro i hi
    exact (R_nbr hi).resolve_left (fun hv => hCh ⟨i,hi,hv⟩)

theorem universal_vertex_prescribed_edge {E : Edges V} (hD : DAG E) (v : V)
    (hUniversal : ∀ q, q ≠ v → Skel E q v) :
    imset E = imset (makeSink E v) ∨
      IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset (makeSink E v))) := by
  apply all_active_in_R_sink_edge hD v
  rintro i ⟨_,q,hq,hn,_⟩
  exact (hn (hUniversal q hq)).elim


/-- Once the zero-union is before v, the exact test for a visible single
outgoing-arrow reversal at v is an exterior collider at its other endpoint. -/
theorem suffix_flip_changes_iff_active {E H : Edges V} {v u : V}
    (hE : DAG E) (hH : DAG H) (hSk : Skel H = Skel E)
    (hOff : OffEqual E H v) (hVin : E v u) (hVout : H u v)
    (hKeep : ∀ i ≠ u, (E v i ↔ H v i))
    (hRE : ∀ i ∈ R E v, E i v) (hRH : ∀ i ∈ R E v, H i v) :
    imset E ≠ imset H ↔ Active E v u := by
  have huv : u ≠ v := fun he => no_loop hE v (he ▸ hVin)
  constructor
  · intro hd
    by_contra hn
    apply hd
    funext S
    by_cases hvS : v ∈ S
    · by_cases hO : Outside E v S
      · have ht : imset E S = 1 ↔ imset H S = 1 := by
          constructor
          · intro he
            obtain ⟨j,hj⟩ := positive_witness he
            have hjv : j ≠ v := fun he => outside_no_v_witness rfl hO (he ▸ hj)
            have hju : j ≠ u := by
              intro heJ
              subst j
              obtain ⟨q,hq,hqv,hqN⟩ := hO
              have hqu : q ≠ u := fun h => hqN (Or.inl (h.symm ▸ hVin))
              exact hn ⟨hVin,q,hqv,fun h => hqN h.symm,hj.2 q hq hqu⟩
            apply witness_positive (j := j)
            refine ⟨hj.1,fun i hi hne => ?_⟩
            by_cases hiv : i = v
            · subst i
              exact (hKeep j hju).mp (hj.2 v hi hne)
            · exact (hOff i j hiv hjv).mp (hj.2 i hi hne)
          · intro he
            obtain ⟨j,hj⟩ := positive_witness he
            have hjv : j ≠ v := fun he => outside_no_v_witness hSk hO (he ▸ hj)
            have hju : j ≠ u := by
              intro h
              subst j
              obtain ⟨rank,hh⟩ := hH
              exact Nat.lt_asymm (hh _ _ hVout) (hh _ _ (hj.2 v hvS huv.symm))
            apply witness_positive (j := j)
            refine ⟨hj.1,fun i hi hne => ?_⟩
            by_cases hiv : i = v
            · subst i
              exact (hKeep j hju).mpr (hj.2 v hi hne)
            · exact (hOff i j hiv hjv).mpr (hj.2 i hi hne)
        rcases binary E S with h0|h1
        · have hh : imset H S = 0 := (binary H _).resolve_right
            (fun h => zero_ne_one (h0.symm.trans (ht.mpr h)))
          exact h0.trans hh.symm
        · exact h1.trans (ht.mp h1).symm
      · rw [all_R_forces_nbr hE hE rfl (fun _ _ => rfl) hRE hvS hO,
          all_R_forces_nbr hE hH hSk (fun _ hv => off_coord hOff hv) hRH hvS hO]
    · exact (off_coord hOff hvS).symm
  · rintro ⟨_,q,hqv,hqN,hqU⟩ hre
    have hqu : q ≠ u := fun he => hqN (Or.inr (he.symm ▸ hVin))
    have hx : imset E ({v,u,q} : Set V) = 1 := collider_positive hVin hqU
    have hy : imset H ({v,u,q} : Set V) = 1 := (congrFun hre _).symm.trans hx
    have hn : ¬ Skel H v q := by rw [hSk]; exact fun h => hqN h.symm
    have hvu := (collider_forces huv.symm hqu hqv.symm hn hy).1
    obtain ⟨rank,hh⟩ := hH
    exact Nat.lt_asymm (hh _ _ hVout) (hh _ _ hvu)


/-- A visible suffix reversal is itself a genuine polytope edge. We prove
the specialized turn lemma directly, without assuming a published theorem. -/
theorem suffix_active_edge {E H : Edges V} {v u : V}
    (hE : DAG E) (hH : DAG H) (hSk : Skel H = Skel E)
    (hOff : OffEqual E H v) (hVin : E v u) (hVout : H u v)
    (hKeep : ∀ i ≠ u, (E v i ↔ H v i))
    (hRE : ∀ i ∈ R E v, E i v) (hRH : ∀ i ∈ R E v, H i v)
    (hA : Active E v u) :
    IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset E) (imset H)) := by
  classical
  have huv : u ≠ v := fun he => no_loop hE v (he ▸ hVin)
  have monotone' {S : Set V} (h : imset H S = 1) : imset E S = 1 := by
    by_cases hvS : v ∈ S
    · by_cases hO : Outside E v S
      · obtain ⟨j,hj⟩ := positive_witness h
        have hjv : j ≠ v := fun he => outside_no_v_witness hSk hO (he ▸ hj)
        have hju : j ≠ u := by
          rintro rfl
          obtain ⟨rank,hr⟩ := hH
          exact Nat.lt_asymm (hr _ _ hVout) (hr _ _ (hj.2 v hvS huv.symm))
        apply witness_positive (j := j)
        refine ⟨hj.1,fun i hi hn => ?_⟩
        by_cases hiv : i = v
        · subst i
          exact (hKeep j hju).mpr (hj.2 v hi hn)
        · exact (hOff i j hiv hjv).mpr (hj.2 i hi hn)
      · exact all_R_forces_nbr hE hE rfl (fun _ _ => rfl) hRE hvS hO
    · exact (off_coord hOff hvS).symm.trans h
  have gain'{S : Set V} (h0 : imset H S = 0) (h1 : imset E S = 1) :
      Witness E S u := by
    have hvS : v ∈ S := by
      by_contra hf
      exact zero_ne_one (h0.symm.trans ((off_coord hOff hf).trans h1))
    have hO : Outside E v S := by
      by_contra hn
      exact zero_ne_one (h0.symm.trans
        (all_R_forces_nbr hE hH hSk (fun _ hv => off_coord hOff hv) hRH hvS hn))
    obtain ⟨j,hj⟩ := positive_witness h1
    have hjv : j ≠ v := fun he => outside_no_v_witness rfl hO (he ▸ hj)
    by_cases hju : j = u
    · exact hju ▸ hj
    · exfalso
      apply zero_witness h0 (j := j)
      refine ⟨hj.1,fun i hi hn => ?_⟩
      by_cases hiv : i = v
      · subst i
        exact (hKeep j hju).mp (hj.2 v hi hn)
      · exact (hOff i j hiv hjv).mp (hj.2 i hi hn)
  obtain ⟨_,q,hqv,hqN,hqu⟩ := hA
  have hqune : q ≠ u := fun he => hqN (Or.inr (he.symm ▸ hVin))
  let T := ParentsPlus E u
  have hvT : v ∈ T := Or.inr hVin
  have hqT : q ∈ T := Or.inr hqu
  have huT : u ∈ T := Or.inl rfl
  have hOT : Outside E v T := ⟨q,hqT,hqv,fun h => hqN h.symm⟩
  have hET : imset E T = 1 := witness_positive (j := u)
    ⟨huT,fun i hi hne => hi.resolve_left hne⟩
  have active_blocks {j : V} (hju : j ≠ u) (hjv : j ≠ v) (hjq : j ≠ q)
      (hp : E j u) (h1 : imset H ({v,j,q} : Set V) = 1) : False := by
    have hN : ¬ Skel H v q := by rw [hSk]; exact fun hp => hqN hp.symm
    have hvj := (collider_forces hjv.symm hjq.symm hqv.symm hN h1).1
    have hju' := (hOff j u hjv huv).mp hp
    obtain ⟨rank,hr⟩ := hH
    have h1 := hr _ _ hvj
    have h2 := hr _ _ hju'
    have h3 := hr _ _ hVout
    omega
  have hHT : imset H T = 0 := (binary H T).resolve_right (by
    intro hh
    obtain ⟨j,hj⟩ := positive_witness hh
    have hjv : j ≠ v := fun he => outside_no_v_witness hSk hOT (he ▸ hj)
    have hju : j ≠ u := by
      rintro rfl
      obtain ⟨rank,hr⟩ := hH
      exact Nat.lt_asymm (hr _ _ hVout) (hr _ _ (hj.2 v hvT huv.symm))
    have hjq : j ≠ q := fun he => hqN (by rw [←he,←hSk]; exact Or.inr (hj.2 v hvT hjv.symm))
    exact active_blocks hju hjv hjq (hj.1.resolve_left hju)
      (collider_positive (hj.2 v hvT hjv.symm) (hj.2 q hqT hjq.symm)))
  rw [segment_symm]
  unfold cim
  apply BinaryEdge.edge_of_unique_coordinate
    (P := {z | ∃ D : Edges V, DAG D ∧ Skel D = Skel E ∧ z = imset D})
    (show imset H ∈ _ from ⟨H,hH,hSk,rfl⟩)
    (show imset E ∈ _ from ⟨E,hE,rfl,rfl⟩)
    (fun _ ⟨F,_,_,he⟩ => he.symm ▸ binary F) T hHT hET
  rintro z ⟨F,hF,hFs,rfl⟩ hAg hFT
  obtain ⟨j,hj⟩ := positive_witness hFT
  have hjv : j ≠ v := fun he => outside_no_v_witness hFs hOT (he ▸ hj)
  have hjq : j ≠ q := fun he => hqN (by rw [←he,←hFs]; exact Or.inr (hj.2 v hvT hjv.symm))
  have hju : j = u := by
    by_contra hne
    let S : Set V := {v,j,q}
    have h1 : imset F S = 1 := collider_positive (hj.2 v hvT hjv.symm) (hj.2 q hqT hjq.symm)
    have heq : imset H S = imset E S := by
      rcases binary H S with h0|h1
      · rcases binary E S with g0|g1
        · exact h0.trans g0.symm
        · have huS := (gain' h0 g1).1
          simp [S,huv,show u ≠ j from Ne.symm hne,hqune.symm] at huS
      · exact h1.trans (monotone' h1).symm
    exact active_blocks hne hjv hjq (hj.1.resolve_left hne)
      ((hAg S heq).symm.trans h1)
  subst j
  funext S
  rcases binary H S with h0|h1
  · rcases binary E S with g0|g1
    · exact (hAg S (h0.trans g0.symm)).trans (h0.trans g0.symm)
    · rw [g1]
      have hw := gain' h0 g1
      refine witness_positive ⟨hw.1,fun i hi hn => ?_⟩
      exact hj.2 i (Or.inr (hw.2 i hi hn)) hn
  · exact (hAg S (h1.trans (monotone' h1).symm)).trans (h1.trans (monotone' h1).symm)


lemma R_eq_for_off {E H : Edges V} {v : V} (hE : DAG E) (hSk : Skel H = Skel E)
    (hOff : OffEqual E H v) : R H v = R E v := by
  have hNbr : Nbr H v = Nbr E v := by simp [Nbr,hSk]
  have hSame {S : Set V} (hss : S ⊆ Nbr E v) : imset H S = imset E S :=
    off_coord hOff (fun hv => nbr_not_self hE v (hss hv))
  ext i
  constructor <;> rintro ⟨S,⟨hss,hn,h0⟩,hi⟩
  · rw [hNbr] at hss
    exact ⟨S,⟨hss,hn,(hSame hss).symm.trans h0⟩,hi⟩
  · exact ⟨S,⟨by rwa [hNbr],hn,(hSame hss).trans h0⟩,hi⟩

lemma makeSink_eq_for_off {E H : Edges V} {v : V} (hSk : Skel H = Skel E)
    (hOff : OffEqual E H v) : makeSink H v = makeSink E v := by
  classical
  funext i j
  apply propext
  by_cases hj : j = v
  · simp [makeSink,hj,hSk]
  by_cases hi : i = v
  · simp [makeSink,hi,hj]
  · simpa [makeSink,hi,hj] using (hOff i j hi hj).symm

noncomputable def activeSet (E : Edges V) (v : V) : Finset V :=
  Finset.univ.filter fun i => Active E v i

noncomputable def childSet (E : Edges V) (v : V) : Finset V :=
  Finset.univ.filter fun i => E v i

lemma mem_activeSet {E : Edges V} {v i : V} : i ∈ activeSet E v ↔ Active E v i := by
  classical
  simp [activeSet]

lemma mem_childSet {E : Edges V} {v i : V} : i ∈ childSet E v ↔ E v i := by
  classical
  simp [childSet]

lemma active_preserved_iff {E H : Edges V} {v i : V} (hne : i ≠ v) (hSk : Skel H = Skel E)
    (hOff : OffEqual E H v) (hSame : E v i ↔ H v i) : Active E v i ↔ Active H v i := by
  constructor <;> rintro ⟨he,q,hq,hN,hP⟩
  · exact ⟨hSame.mp he,q,hq,by simpa only [hSk] using hN,(hOff q i hq hne).mp hP⟩
  · exact ⟨hSame.mpr he,q,hq,by simpa only [hSk] using hN,(hOff q i hq hne).mpr hP⟩

def flipChild (E : Edges V) (v u : V) : Edges V :=
  fun i j => if i = v ∧ j = u then False
    else if i = u ∧ j = v then True else E i j

lemma flip_earliest {E : Edges V} (hD : DAG E) (v : V)
    (hR : ∀ i ∈ R E v, E i v) (hNS : ¬ Sink E v) :
    ∃ u, E v u ∧ DAG (flipChild E v u) ∧ Skel (flipChild E v u) = Skel E ∧
      OffEqual E (flipChild E v u) v ∧ flipChild E v u u v ∧
      (∀ i ≠ u, E v i ↔ flipChild E v u v i) ∧ (∀ i ∈ R E v, flipChild E v u i v) := by
  classical
  obtain ⟨anyChild,hc⟩ : ∃ i, E v i := by simpa [Sink] using hNS
  obtain ⟨r,hr⟩ := hD
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image (childSet E v) r ⟨anyChild,mem_childSet.mpr hc⟩
  have heu := mem_childSet.mp hu
  have huv : u ≠ v := fun h => no_loop ⟨r,hr⟩ v (h ▸ heu)
  have hOutU (i : V) (hi : E v i) : i ∈ U E v := by
    refine ⟨Or.inl hi,fun h => ?_⟩
    exact Nat.lt_asymm (hr _ _ hi) (hr _ _ (hR i h))
  let H := flipChild E v u
  have hb : H u v := by simp [H,flipChild,huv]
  have hn : ¬ H v u := by simp [H,flipChild]
  have hOpp : ¬ E u v := fun h => Nat.lt_asymm (hr _ _ heu) (hr _ _ h)
  have ho : OffEqual E H v := by intro i j hi hj; simp [H,flipChild,hi,hj]
  have hK : ∀ i ≠ u, E v i ↔ H v i := by intro i hi; simp [H,flipChild,hi,huv.symm]
  have hI : ∀ i ≠ u, E i v ↔ H i v := by intro i hi; simp [H,flipChild,hi,huv.symm]
  refine ⟨u,heu,?_,?_,ho,hb,hK,fun i hi => ?_⟩
  · let s : V → ℕ := fun i => if i = v then 2*r u+1 else 2*r i
    refine ⟨s,fun i j he => ?_⟩
    by_cases hj : j = v
    · subst j
      by_cases hi : i = u
      · subst i
        simp [s,huv]
      · have hei := (hI i hi).mpr he
        have hiv : i ≠ v := fun eq => no_loop ⟨r,hr⟩ v (eq ▸ hei)
        have h1 := hr _ _ hei
        have h2 := hr _ _ heu
        simp [s,hiv]
        omega
    · by_cases hi : i = v
      · subst i
        have hju : j ≠ u := fun eq => hn (eq ▸ he)
        have hej := (hK j hju).mpr he
        have hle := hm j (mem_childSet.mpr hej)
        have hg := U_clique (hOutU u heu) (hOutU j hej) hju.symm
        have hlt : r u < r j := hg.elim (hr u j) (fun hh => by have := hr _ _ hh; omega)
        simp [s,hj]
        omega
      · have hh := hr _ _ ((ho i j hi hj).mpr he)
        simp [s,hi,hj]
        omega
  · funext i j
    apply propext
    by_cases h1 : i = v
    · subst i
      by_cases hj : j = u
      · subst j
        simp [Skel,flipChild,huv,huv.symm,heu,hOpp]
      · exact or_congr (hK j hj).symm (hI j hj).symm
    · by_cases h2 : j = v
      · subst j
        by_cases hi : i = u
        · subst i
          simp [Skel,flipChild,huv,huv.symm,heu,hOpp]
        · exact or_congr (hI i hi).symm (hK i hi).symm
      · exact or_congr (ho i j h1 h2).symm (ho j i h2 h1).symm
  · by_cases he : i = u
    · exact he.symm ▸ hb
    · exact (hI i he).mp (hR i hi)

lemma child_erase {E H : Edges V} {v u : V} (hGone : ¬ H v u)
    (hK : ∀ i ≠ u, E v i ↔ H v i) : childSet H v = (childSet E v).erase u := by
  classical
  ext i
  simp only [Finset.mem_erase,mem_childSet]
  by_cases he : i = u
  · subst i
    simp [hGone]
  · simp [he,hK i he]

lemma active_erase {E H : Edges V} {v u : V} (hH : DAG H) (hGone : ¬ H v u)
    (hSk : Skel H = Skel E) (hOff : OffEqual E H v)
    (hK : ∀ i ≠ u, E v i ↔ H v i) : activeSet H v = (activeSet E v).erase u := by
  classical
  ext i
  simp only [Finset.mem_erase,mem_activeSet]
  by_cases he : i = u
  · subst i
    simp [Active,hGone]
  · by_cases hiv : i = v
    · subst i
      simp [Active,no_loop hH,hK v he]
    · simp [he,active_preserved_iff hiv hSk hOff (hK i he)]

/-- The ambient edges form a walk whose every vertex has a DAG
representative keeping all arrows not incident to the marked vertex. -/
def StarVertices (O : Edges V) (v : V) : Set (Set V → ℝ) :=
  {x | ∃ D : Edges V, DAG D ∧ Skel D = Skel O ∧ OffEqual O D v ∧ x = imset D}

inductive StarWalkLE (O : Edges V) (v : V) :
    ℕ → (Set V → ℝ) → (Set V → ℝ) → Prop
  | nil {n x} : x ∈ StarVertices O v → StarWalkLE O v n x x
  | cons {k x y z} : x ∈ StarVertices O v → x ≠ y →
      IsExtreme ℝ (cim (Skel O)) (segment ℝ x y) →
      StarWalkLE O v k y z → StarWalkLE O v (k+1) x z

lemma StarWalkLE.toWalk {O : Edges V} {v : V} {n : ℕ} {x y : Set V → ℝ}
    (h : StarWalkLE O v n x y) : WalkLE (cim (Skel O)) n x y := by
  induction h with
  | nil _ => exact .nil _ _
  | cons _ hne he _ ih => exact .cons hne he ih

theorem suffix_walk_aux (n : ℕ) {E : Edges V} (hD : DAG E) (v : V)
    (O : Edges V) (hOs : Skel E = Skel O) (hOo : OffEqual O E v)
    (hR : ∀ i ∈ R E v, E i v) (hn : (childSet E v).card = n) :
    StarWalkLE O v (activeSet E v).card (imset E) (imset (makeSink E v)) := by
  classical
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    by_cases hs : Sink E v
    · have heq : imset E = imset (makeSink E v) := by
        funext S
        by_cases hv : v ∈ S
        · exact sink_imsets_on (makeSink_skel hD v).symm hs (makeSink_is_sink E v) hv
        · exact (makeSink_off E hv).symm
      rw [←heq]
      exact .nil ⟨E,hD,hOs,hOo,rfl⟩
    · obtain ⟨u,hu,hHd,hSk,hOff,hHuv,hK,hRH⟩ := flip_earliest hD v hR hs
      let H := flipChild E v u
      have hGone : ¬ H v u := by simp [H,flipChild]
      have hsCard : (childSet H v).card < n := by
        rw [child_erase hGone hK,←hn]
        exact Finset.card_erase_lt_of_mem (mem_childSet.mpr hu)
      have rEq : R H v = R E v := R_eq_for_off hD hSk hOff
      have hRx : ∀ i ∈ R H v, H i v := fun i hi => hRH i (rEq ▸ hi)
      have hNewOff : OffEqual O H v := fun i j hi hj => (hOo i j hi hj).trans (hOff i j hi hj)
      have hw := ih _ hsCard (E := H) hHd (hSk.trans hOs) hNewOff hRx rfl
      rw [makeSink_eq_for_off hSk hOff] at hw
      have hAeq := active_erase hHd hGone hSk hOff hK
      by_cases hA : Active E v u
      · have hmem := mem_activeSet.mpr hA
        have hc := Finset.card_erase_add_one hmem
        rw [←hc,←hAeq]
        exact .cons ⟨E,hD,hOs,hOo,rfl⟩
          ((suffix_flip_changes_iff_active hD hHd hSk hOff hu hHuv hK hR hRH).mpr hA)
          (by rw [←hOs]; exact suffix_active_edge hD hHd hSk hOff hu hHuv hK hR hRH hA) hw
      · rw [hAeq,Finset.erase_eq_of_notMem (fun h => hA (mem_activeSet.mp h))] at hw
        have heq : imset E = imset H := by
          by_contra hh
          exact hA ((suffix_flip_changes_iff_active hD hHd hSk hOff hu hHuv hK hR hRH).mp hh)
        rw [heq]
        exact hw


noncomputable def lateSet (E : Edges V) (v : V) : Finset V :=
  (activeSet E v).filter fun i => i ∉ R E v

noncomputable def batchCost (E : Edges V) (v : V) : ℕ :=
  if ∃ i ∈ R E v, E v i then 1 else 0

lemma active_after_batch {E H : Edges V} {v : V} (hH : DAG H) (hSk : Skel H = Skel E)
    (hB : Batch E H v) : activeSet H v = lateSet E v := by
  classical
  obtain ⟨hOff,hIn,hOut,hKeep,hR⟩ := hB
  ext i
  simp only [lateSet,Finset.mem_filter,mem_activeSet]
  by_cases hir : i ∈ R E v
  · have hf : ¬ H v i := by
      intro hi
      obtain ⟨r,hh⟩ := hH
      exact Nat.lt_asymm (hh _ _ hi) (hh _ _ (hR i hir))
    simp [Active,hf,hir]
  · by_cases hne : i = v
    · subst i
      have hNE : ¬ E v v := fun he => no_loop hH v (hIn v he)
      simp [Active,no_loop hH,hNE]
    · simp [hir,active_preserved_iff hne hSk hOff (hKeep i hir).symm]

/-- Bound the number of genuine polytope edges to the prescribed sink.
Every move in the construction only reorients arrows touching v. -/
theorem prescribed_sink_sweep_bound {E : Edges V} (hD : DAG E) (v : V) :
    StarWalkLE E v ((lateSet E v).card + batchCost E v)
      (imset E) (imset (makeSink E v)) := by
  classical
  by_cases hCh : ∃ i ∈ R E v, E v i
  · let H := moveBatch E v
    have hd : DAG H := moveBatch_dag hD v hCh
    have hsk : Skel H = Skel E := moveBatch_skel E v
    have hb : Batch E H v := moveBatch_batch hD v
    have hReq : R H v = R E v := R_eq_for_off hD hsk hb.1
    have hRh : ∀ i ∈ R H v, H i v := fun i hi => hb.2.2.2.2 i (hReq ▸ hi)
    have hw := suffix_walk_aux _ hd v E hsk hb.1 hRh rfl
    rw [active_after_batch hd hsk hb,makeSink_eq_for_off hsk hb.1] at hw
    have hn : imset E ≠ imset H := by
      intro hh
      let T := insert v (R E v)
      have he := congrFun hh T
      have hH1 : imset H T = 1 := witness_positive (j := v)
        ⟨by simp [T],fun i hi hn => hb.2.2.2.2 i (hi.resolve_left hn)⟩
      rcases (insert_nbr_positive_iff hD R_nbr).mp (he.trans hH1) with h0|h1
      · exact zero_ne_one ((R_zero E v).symm.trans h0)
      · obtain ⟨i,hi,hc⟩ := hCh
        obtain ⟨r,hr⟩ := hD
        exact Nat.lt_asymm (hr _ _ hc) (hr _ _ (h1 i hi))
    simpa only [batchCost,if_pos hCh] using
      (StarWalkLE.cons ⟨E,hD,rfl,fun _ _ _ _ => Iff.rfl,rfl⟩
        hn (moveBatch_genuine_edge hD v hCh) hw)
  · have hR : ∀ i ∈ R E v, E i v := fun i hi =>
      (R_nbr hi).resolve_left (fun hh => hCh ⟨i,hi,hh⟩)
    have hLate : lateSet E v = activeSet E v := by
      ext i
      simp only [lateSet,Finset.mem_filter,mem_activeSet]
      exact ⟨And.left,fun hi => ⟨hi,fun hr => hCh ⟨i,hr,hi.1⟩⟩⟩
    simpa only [batchCost,if_neg hCh,hLate,Nat.add_zero] using
      suffix_walk_aux _ hD v E rfl (fun _ _ _ _ => Iff.rfl) hR rfl

end SinkEdge.Sweep
#print axioms SinkEdge.Sweep.moveBatch_genuine_edge
#print axioms SinkEdge.Sweep.all_active_in_R_sink_edge
#print axioms SinkEdge.Sweep.universal_vertex_prescribed_edge
#print axioms SinkEdge.Sweep.suffix_active_edge
#print axioms SinkEdge.Sweep.prescribed_sink_sweep_bound

namespace ConeCuts
open Set
variable {I : Type*}
abbrev Space (I : Type*) := I → ℝ
abbrev Inequality (I : Type*) := (Space I →ₗ[ℝ] ℝ) × ℝ
def CutOK (L : Set (Inequality I)) (x : Space I) : Prop :=
  ∀ l ∈ L, l.1 x = l.2

lemma valid_hull {P : Set (Space I)} {L : Set (Inequality I)}
    (h : ∀ x ∈ P, ∀ l ∈ L, l.1 x ≤ l.2) :
    ∀ x ∈ convexHull ℝ P, ∀ l ∈ L, l.1 x ≤ l.2 := by
  apply convexHull_min (t := {x | ∀ l ∈ L, l.1 x ≤ l.2}) h
  intro x hx y hy a b ha hb hab l hl
  simp only [map_add,map_smul,smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx l hl) ha
  have h2 := mul_le_mul_of_nonneg_left (hy l hl) hb
  calc
    _ ≤ a*l.2 + b*l.2 := add_le_add h1 h2
    _ = l.2 := by rw [←add_mul,hab,one_mul]

lemma mix_cut {L : Set (Inequality I)} {x y : Space I} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hx : ∀ l ∈ L, l.1 x ≤ l.2) (hy : ∀ l ∈ L, l.1 y ≤ l.2)
    (h : CutOK L (a • x + b • y)) : CutOK L x ∧ CutOK L y := by
  have pair (l : Inequality I) (hl : l ∈ L) : l.1 x = l.2 ∧ l.1 y = l.2 := by
    have he := h l hl
    simp only [map_add,map_smul,smul_eq_mul] at he
    have hxx := sub_nonneg.mpr (hx l hl)
    have hyy := sub_nonneg.mpr (hy l hl)
    have hz : a*(l.2-l.1 x)+b*(l.2-l.1 y)=0 := by
      calc
        _ = (a+b)*l.2 - (a*l.1 x+b*l.1 y) := by ring
        _ = 0 := by rw [hab,he,one_mul,sub_self]
    have h1 : a*(l.2-l.1 x)=0 := by nlinarith [mul_nonneg hb.le hyy,mul_nonneg ha.le hxx]
    have h2 : b*(l.2-l.1 y)=0 := by nlinarith [mul_nonneg hb.le hyy,mul_nonneg ha.le hxx]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha.ne') |>.symm,
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hb.ne') |>.symm⟩
  exact ⟨fun l h => (pair l h).1,fun l h => (pair l h).2⟩

/-- Intersect any collection of valid linear inequalities at equality. -/
theorem cut_face {P : Set (Space I)} {L : Set (Inequality I)}
    (h : ∀ x ∈ P, ∀ l ∈ L, l.1 x ≤ l.2) :
    IsExtreme ℝ (convexHull ℝ P) (convexHull ℝ (P ∩ {x | CutOK L x})) := by
  let C := convexHull ℝ (P ∩ {x | CutOK L x})
  have c0 : C ⊆ {x | CutOK L x} := by
    apply convexHull_min (fun _ hx => hx.2)
    intro x hx y hy a b ha hb hab l hl
    simp only [map_add,map_smul,smul_eq_mul,hx l hl,hy l hl,←add_mul,hab,one_mul]
  have copy : ∀ x ∈ convexHull ℝ P, CutOK L x → x ∈ C := by
    apply convexHull_min (t := {x | CutOK L x → x ∈ C} ∩ convexHull ℝ P)
      (s := P) ?_ ?_ |>.trans (fun _ hx => hx.1)
    · intro x hx
      exact ⟨fun hc => subset_convexHull _ _ ⟨hx,hc⟩,subset_convexHull _ _ hx⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨?_,convex_convexHull ℝ P hx.2 hy.2 ha hb hab⟩
      intro hz
      rcases ha.eq_or_lt with hea|hsa
      · rw [←hea,zero_smul,zero_add,show b=1 by linarith,one_smul] at hz ⊢
        exact hy.1 hz
      rcases hb.eq_or_lt with heb|hsb
      · rw [←heb,zero_smul,add_zero,show a=1 by linarith,one_smul] at hz ⊢
        exact hx.1 hz
      obtain ⟨h1,h2⟩ := mix_cut hsa hsb hab (valid_hull h x hx.2) (valid_hull h y hy.2) hz
      exact convex_convexHull ℝ _ (hx.1 h1) (hy.1 h2) ha hb hab
  refine ⟨convexHull_mono (fun _ h => h.1),?_⟩
  intro x hx y hy z hz hzx
  rcases hzx with ⟨a,b,ha,hb,hab,rfl⟩
  exact copy x hx (mix_cut ha hb hab (valid_hull h x hx) (valid_hull h y hy) (c0 hz)).1

noncomputable def coord (i : I) : Space I →ₗ[ℝ] ℝ :=
  { toFun := fun x => x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem coord_apply (i : I) (x : Space I) : coord i x = x i := rfl

end ConeCuts

namespace SinkEdge.Cone
open Set Classical Sweep ConeCuts
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type*} [Fintype V] [DecidableEq V]

def Universal (E : Edges V) (v : V) : Prop := ∀ i, i ≠ v → Skel E v i
def Source (E : Edges V) (v : V) : Prop := ∀ i, ¬ E i v
def base (v : V) (S : Set V) : Prop := v ∉ S ∧ S.Nonempty

noncomputable def makeSource (E : Edges V) (v : V) : Edges V := by
  classical
  exact fun i j => if i = v then j ≠ v ∧ Skel E i j else j ≠ v ∧ E i j

lemma makeSource_dag {E : Edges V} (hE : DAG E) (v : V) : DAG (makeSource E v) := by
  classical
  obtain ⟨r,hr⟩ := hE
  refine ⟨fun i => if i = v then 0 else r i+1,fun i j he => ?_⟩
  by_cases hi : i = v
  · have hj : j ≠ v := (show j ≠ v ∧ Skel E i j by simpa [makeSource,hi] using he).1
    simp [hi,hj]
  · obtain ⟨hj,he⟩ : j ≠ v ∧ E i j := by simpa [makeSource,hi] using he
    simpa [hi,hj] using hr i j he

lemma makeSource_skel {E : Edges V} (hE : DAG E) (v : V) : Skel (makeSource E v) = Skel E := by
  classical
  funext i j
  apply propext
  by_cases hi : i = v <;> by_cases hj : j = v
  · subst i; subst j; simp [makeSource,Skel,no_loop hE]
  · simp [makeSource,Skel,hi,hj]
  · simp [makeSource,Skel,hi,hj,or_comm]
  · simp [makeSource,Skel,hi,hj]

lemma makeSource_source (E : Edges V) (v : V) : Source (makeSource E v) v := by
  intro i
  by_cases hi : i = v <;> simp [makeSource,hi]

lemma makeSource_off (E : Edges V) (v : V) : OffEqual E (makeSource E v) v := by
  intro i j hi hj
  simp [makeSource,hi,hj]

lemma makeSink_off_edges (E : Edges V) (v : V) : OffEqual E (makeSink E v) v := by
  intro i j hi hj
  simp [makeSink,hi,hj]

lemma universal_nbr {E : Edges V} {v : V} (hU : Universal E v) {S : Set V}
    (hS : v ∉ S) : S ⊆ Nbr E v :=
  fun i hi => hU i (fun hn => hS (hn ▸ hi))

lemma source_upper {E : Edges V} (hD : DAG E) {v : V} (hU : Universal E v)
    (hS : Source E v) {T : Set V} (hT : base v T) :
    imset E (insert v T) = imset E T := by
  have ho := insert_nbr_positive_iff hD (universal_nbr hU hT.1)
  obtain ⟨i,hi⟩ := hT.2
  have h1 : imset E (insert v T) = 1 ↔ imset E T = 1 :=
    ho.trans (or_iff_left_of_imp (fun h => (hS i (h i hi)).elim))
  rcases binary E T with hz|hp
  · exact ((binary E _).resolve_right (fun he => zero_ne_one (hz.symm.trans (h1.mp he)))).trans hz.symm
  · exact (h1.mpr hp).trans hp.symm

lemma sink_upper {E : Edges V} (hD : DAG E) {v : V} (hU : Universal E v)
    (hS : Sink E v) {T : Set V} (hT : v ∉ T) :
    imset E (insert v T) = 1 := by
  apply (insert_nbr_positive_iff hD (universal_nbr hU hT)).mpr
  exact Or.inr (fun i hi => (universal_nbr hU hT hi).resolve_left (hS i))

lemma insert_empty_bit (E : Edges V) (v : V) :
    imset E (insert v (∅ : Set V)) = 1 := by
  apply witness_positive (j := v)
  simp [Witness]

lemma empty_bit (E : Edges V) : imset E (∅ : Set V) = 0 := by
  simp [imset,Witness]

lemma split_determine {E F : Edges V} {v : V}
    (hA : ∀ S, base v S → imset E S = imset F S)
    (hB : ∀ S, base v S → imset E (insert v S) = imset F (insert v S)) :
    imset E = imset F := by
  funext S
  by_cases hv : v ∈ S
  · let T := S \ {v}
    have hTS : insert v T = S := by
      ext i
      simp only [T,mem_insert_iff,mem_diff,mem_singleton_iff]
      constructor
      · rintro (rfl|h)
        · exact hv
        · exact h.1
      · intro hi
        by_cases he : i = v
        · exact Or.inl he
        · exact Or.inr ⟨hi,he⟩
    rw [←hTS]
    by_cases ht : T.Nonempty
    · exact hB T ⟨by simp [T],ht⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp ht,insert_empty_bit,insert_empty_bit]
  · by_cases hs : S.Nonempty
    · exact hA S ⟨hv,hs⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hs,empty_bit,empty_bit]

def BadPair (E : Edges V) (v i j : V) : Prop :=
  i ≠ v ∧ j ≠ v ∧ i ≠ j ∧ ¬ Skel E i j

def bad (E : Edges V) (v : V) : Set V := {i | ∃ j, BadPair E v i j}

lemma bad_pair_comm {E : Edges V} {v i j : V} (h : BadPair E v i j) : BadPair E v j i :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun hn => h.2.2.2 hn.symm⟩
lemma bad_excl {E : Edges V} {v : V} : v ∉ bad E v :=
  fun ⟨_,h⟩ => h.1 rfl

lemma bad_zero (E : Edges V) (v : V) : imset E (bad E v) = 0 := by
  apply (binary E _).resolve_right
  intro h
  obtain ⟨i,hi⟩ := positive_witness h
  obtain ⟨j,hj⟩ := hi.1
  exact hj.2.2.2 (Or.inr (hi.2 j ⟨i,bad_pair_comm hj⟩ hj.2.2.1.symm))

lemma bad_pair_zero {E : Edges V} {v i j : V} (h : BadPair E v i j) :
    imset E ({i,j} : Set V) = 0 := by
  apply (binary E _).resolve_right
  intro h1
  obtain ⟨w,hw⟩ := positive_witness h1
  have hm : w=i ∨ w=j := by simpa using hw.1
  rcases hm with rfl|rfl
  · exact h.2.2.2 (Or.inr (hw.2 j (by simp) h.2.2.1.symm))
  · exact h.2.2.2 (Or.inl (hw.2 i (by simp) h.2.2.1))

lemma bad_pair_base {E : Edges V} {v i j : V} (h : BadPair E v i j) :
    base v ({i,j} : Set V) := by
  exact ⟨by simp [h.1.symm,h.2.1.symm],⟨i,by simp⟩⟩

theorem own_source_step {E : Edges V} (hE : DAG E) (v : V) (hU : Universal E v) :
    imset (makeSource E v) = imset E ∨
      IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset (makeSource E v)) (imset E)) := by
  classical
  let H := makeSource E v
  have hD : DAG H := makeSource_dag hE v
  have hSk : Skel H = Skel E := makeSource_skel hE v
  have upper (T : Set V) (hT : base v T) : imset H (insert v T) = imset E T :=
    (source_upper hD (by intro i hi; rw [hSk]; exact hU i hi) (makeSource_source E v) hT).trans
      (off_coord (makeSource_off E v) hT.1)
  by_cases heq : imset H = imset E
  · exact Or.inl heq
  right
  let Q (T : Set V) := base v T ∧ imset E T = 0 ∧ imset E (insert v T) = 1
  let R : Set V := {i | ∃ T, Q T ∧ i ∈ T}
  have hQ : ∃ T, Q T := by
    by_contra hn
    apply heq
    apply split_determine (v := v) (fun _ hT => off_coord (makeSource_off E v) hT.1)
    intro T hT
    rw [upper T hT]
    rcases binary E T with hz|hp
    · have hf := (binary E (insert v T)).resolve_right (fun h => hn ⟨T,hT,hz,h⟩)
      exact hz.trans hf.symm
    · exact hp.trans ((insert_nbr_positive_iff hE (universal_nbr hU hT.1)).mpr (Or.inl hp)).symm
  have hvR : v ∉ R := fun ⟨T,hT,hv⟩ => hT.1.1 hv
  have hnR : R.Nonempty := by
    obtain ⟨T,hT⟩ := hQ
    obtain ⟨i,hi⟩ := hT.1.2
    exact ⟨i,⟨T,hT,hi⟩⟩
  have h0 : imset E R = 0 := (binary E _).resolve_right (by
    intro h
    obtain ⟨j,hj⟩ := positive_witness h
    obtain ⟨T,hT,hjT⟩ := hj.1
    exact zero_witness hT.2.1 (witness_restrict hj (fun i hi => ⟨T,hT,hi⟩) hjT))
  have hP : ∀ i ∈ R, E i v := by
    rintro i ⟨T,hT,hi⟩
    rcases (insert_nbr_positive_iff hE (universal_nbr hU hT.1.1)).mp hT.2.2 with hp|hp
    · exact (zero_ne_one (hT.2.1.symm.trans hp)).elim
    · exact hp i hi
  have hx : imset H (insert v R) = 0 := (upper _ ⟨hvR,hnR⟩).trans h0
  have hy : imset E (insert v R) = 1 := witness_positive (j := v)
    ⟨by simp,fun i hi hn => hP i (hi.resolve_left hn)⟩
  unfold cim
  apply BinaryEdge.edge_of_unique_coordinate
    (P := {z | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧ z = imset F})
    (show imset H ∈ _ from ⟨H,hD,hSk,rfl⟩)
    (show imset E ∈ _ from ⟨E,hE,rfl,rfl⟩)
    (fun _ ⟨F,_,_,he⟩ => he.symm ▸ binary F) (insert v R) hx hy
  rintro z ⟨F,hF,hFs,rfl⟩ hAg hFt
  have hUF : Universal F v := by intro i hi; rw [hFs]; exact hU i hi
  have lower (T : Set V) (hT : v ∉ T) : imset F T = imset E T :=
    (hAg T (off_coord (makeSource_off E v) hT)).trans (off_coord (makeSource_off E v) hT)
  have hpF : ∀ i ∈ R, F i v := by
    rcases (insert_nbr_positive_iff hF (universal_nbr hUF hvR)).mp hFt with hh|hh
    · exact (zero_ne_one (((lower R hvR).trans h0).symm.trans hh)).elim
    · exact hh
  apply split_determine (v := v) (fun T hT => lower T hT.1)
  intro T hT
  have hor := upper T hT
  rcases binary E (insert v T) with hb|hb
  · have ha := (binary E T).resolve_right (fun hh => zero_ne_one (hb.symm.trans
      ((insert_nbr_positive_iff hE (universal_nbr hU hT.1)).mpr (Or.inl hh))))
    exact (hAg _ (hor.trans (ha.trans hb.symm))).trans (hor.trans (ha.trans hb.symm))
  · rcases binary E T with ha|ha
    · apply Eq.trans _ hb.symm
      apply (insert_nbr_positive_iff hF (universal_nbr hUF hT.1)).mpr
      exact Or.inr (fun i hi => hpF i ⟨T,⟨hT,ha,hb⟩,hi⟩)
    · exact (hAg _ (hor.trans (ha.trans hb.symm))).trans (hor.trans (ha.trans hb.symm))

def lifts (E : Edges V) (v : V) : Set (Set V → ℝ) :=
  {x | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧
    (Source F v ∨ Sink F v) ∧ x = imset F}
def gens (E : Edges V) : Set (Set V → ℝ) :=
  {x | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧ x = imset F}

noncomputable def baseCuts (E : Edges V) (v : V) : Set (Inequality (Set V)) :=
  {h | ∃ i j, BadPair E v i j ∧ h =
    (coord (insert v (bad E v)) - coord (insert v ({i,j} : Set V)), 0)}

lemma same_bad {E F : Edges V} {v : V} (hs : Skel F = Skel E) : bad F v = bad E v := by
  ext i
  simp [bad,BadPair,hs]

lemma baseCuts_valid {E : Edges V} {v : V} (hU : Universal E v) :
    ∀ x ∈ gens E, ∀ h ∈ baseCuts E v, h.1 x ≤ h.2 := by
  rintro x ⟨F,hF,hFs,rfl⟩ l ⟨i,j,hij,rfl⟩
  have hUf : Universal F v := by intro k hk; rw [hFs]; exact hU k hk
  change imset F (insert v (bad E v)) - imset F (insert v ({i,j} : Set V)) ≤ 0
  rcases binary F (insert v (bad E v)) with hz|hp
  · rcases binary F (insert v ({i,j} : Set V)) with g|g <;> rw [hz,g] <;> norm_num
  · have hz : imset F (bad E v) = 0 := by rw [←same_bad hFs]; exact bad_zero _ _
    rcases (insert_nbr_positive_iff hF (universal_nbr hUf bad_excl)).mp hp with hh|hh
    · exact (zero_ne_one (hz.symm.trans hh)).elim
    · have ht := (insert_nbr_positive_iff hF (universal_nbr hUf (bad_pair_base hij).1)).mpr
        (Or.inr (fun k hk => by
          have hm : k=i ∨ k=j := by simpa using hk
          rcases hm with rfl|rfl
          · exact hh _ ⟨_,hij⟩
          · exact hh _ ⟨_,bad_pair_comm hij⟩))
      rw [hp,ht,sub_self]

lemma bad_to_sink_upper {E : Edges V} {v : V} (hD : DAG E) (hU : Universal E v)
    (hp : imset E (insert v (bad E v)) = 1) (T : Set V) :
    imset E (insert v T) = 1 := by
  classical
  have hP : ∀ i ∈ bad E v, E i v :=
    ((insert_nbr_positive_iff hD (universal_nbr hU bad_excl)).mp hp).resolve_left
      (fun he => zero_ne_one ((bad_zero E v).symm.trans he))
  obtain ⟨r,hr⟩ := hD
  let P := Finset.univ.filter (fun i => i ∈ insert v T)
  have hP' (i : V) : i ∈ P ↔ i ∈ insert v T := by simp [P]
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image P r ⟨v,(hP' _).2 (by simp)⟩
  have hNot : j ∉ bad E v := by
    intro hh
    have h1 := hr _ _ (hP j hh)
    have h2 := hmax v ((hP' _).2 (by simp))
    omega
  apply witness_positive (j := j)
  refine ⟨(hP' _).1 hj,fun i hi hne => ?_⟩
  have hAdj : Skel E i j := by
    by_cases hjv : j=v
    · subst j
      exact (hU i hne).symm
    by_cases hiv : i=v
    · subst i
      exact hU _ hjv
    by_contra hNA
    exact hNot ⟨i,⟨hjv,hiv,hne.symm,fun he => hNA he.symm⟩⟩
  exact hAdj.resolve_right (fun he => Nat.not_lt_of_ge (hmax i ((hP' _).2 hi)) (hr _ _ he))

lemma zero_all_bad_source_upper {E : Edges V} {v : V} (hD : DAG E) (hU : Universal E v)
    (hZ : ∀ i j, BadPair E v i j → imset E (insert v ({i,j} : Set V)) = 0)
    {T : Set V} (hT : base v T) :
    imset E (insert v T) = imset E T := by
  rcases binary E T with hz|hp
  · apply Eq.trans _ hz.symm
    apply (binary E _).resolve_right
    intro h
    have hParents := ((insert_nbr_positive_iff hD (universal_nbr hU hT.1)).mp h).resolve_left
      (fun he => zero_ne_one (hz.symm.trans he))
    have hClique : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Skel E i j := by
      intro i hi j hj hij
      by_contra hn
      have hPair : BadPair E v i j := ⟨fun he => hT.1 (he ▸ hi),fun he => hT.1 (he ▸ hj),hij,hn⟩
      have he : imset E (insert v ({i,j} : Set V)) = 1 := by
        apply (insert_nbr_positive_iff hD (universal_nbr hU (bad_pair_base hPair).1)).mpr
        apply Or.inr
        intro k hk
        have hm : k=i ∨ k=j := by simpa using hk
        rcases hm with rfl|rfl
        · exact hParents _ hi
        · exact hParents _ hj
      exact zero_ne_one ((hZ _ _ hPair).symm.trans he)
    exact zero_ne_one (hz.symm.trans (imset_clique hD hT.2 hClique))
  · exact ((insert_nbr_positive_iff hD (universal_nbr hU hT.1)).mpr (Or.inl hp)).trans hp.symm

lemma cuts_lifts_eq {E : Edges V} {v : V} (hU : Universal E v) :
    gens E ∩ {x | CutOK (baseCuts E v) x} = lifts E v := by
  ext x
  constructor
  · rintro ⟨⟨F,hF,hFs,rfl⟩,hc⟩
    have hUF : Universal F v := by intro i hi; rw [hFs]; exact hU _ hi
    have hv : bad F v = bad E v := same_bad hFs
    rcases binary F (insert v (bad E v)) with hz|hp
    · have hZero : ∀ i j, BadPair F v i j → imset F (insert v ({i,j} : Set V)) = 0 := by
        intro i j hP
        have he : BadPair E v i j := by simpa [BadPair,hFs] using hP
        have hC := hc _ (show _ ∈ baseCuts E v from ⟨i,j,he,rfl⟩)
        change imset F (insert v (bad E v)) - imset F (insert v ({i,j} : Set V)) = 0 at hC
        linarith
      refine ⟨makeSource F v,makeSource_dag hF v,(makeSource_skel hF v).trans hFs,
        Or.inl (makeSource_source F v),?_⟩
      apply split_determine (v := v)
      · exact fun _ hT => (off_coord (makeSource_off F v) hT.1).symm
      · intro T hT
        have hD := makeSource_dag hF v
        have hUS : Universal (makeSource F v) v := by
          intro i hi; rw [makeSource_skel hF v]; exact hUF i hi
        rw [zero_all_bad_source_upper hF hUF hZero hT,
          source_upper hD hUS (makeSource_source F v) hT,off_coord (makeSource_off F v) hT.1]
    · refine ⟨makeSink F v,makeSink_dag hF v,(makeSink_skel hF v).trans hFs,
        Or.inr (makeSink_is_sink F v),?_⟩
      apply split_determine (v := v)
      · exact fun _ hT => (makeSink_off F hT.1).symm
      · intro T hT
        have hu : Universal (makeSink F v) v := by
          intro i hi; rw [makeSink_skel hF v]; exact hUF i hi
        rw [bad_to_sink_upper hF hUF (hv.symm ▸ hp),
          sink_upper (makeSink_dag hF v) hu (makeSink_is_sink F v) hT.1]
  · rintro ⟨F,hF,hFs,hL,rfl⟩
    refine ⟨⟨F,hF,hFs,rfl⟩,?_⟩
    rintro l ⟨i,j,hij,rfl⟩
    have hUF : Universal F v := by intro i hi; rw [hFs]; exact hU _ hi
    have hb : base v (bad E v) := ⟨bad_excl,⟨i,⟨j,hij⟩⟩⟩
    change imset F (insert v (bad E v)) - imset F (insert v ({i,j} : Set V)) = 0
    rcases hL with hS|hS
    · have hP : BadPair F v i j := by simpa [BadPair,hFs] using hij
      rw [source_upper hF hUF hS hb,source_upper hF hUF hS (bad_pair_base hij),
        ←same_bad hFs,bad_zero,bad_pair_zero hP,sub_self]
    · rw [sink_upper hF hUF hS hb.1,sink_upper hF hUF hS (bad_pair_base hij).1,sub_self]

theorem two_layers_face {E : Edges V} {v : V} (hU : Universal E v) :
    IsExtreme ℝ (cim (Skel E)) (convexHull ℝ (lifts E v)) := by
  rw [← cuts_lifts_eq hU]
  exact cut_face (baseCuts_valid hU)


noncomputable def crossCuts (E : Edges V) (v : V) (x y : Set V → ℝ) :
    Set (Inequality (Set V)) :=
  let tag := coord (insert v (bad E v))
  {l | ∃ S, base v S ∧
    ((x S = 0 ∧ l = (tag - coord (insert v S), 0)) ∨
     (x S = 1 ∧ l = (coord (insert v S), 1)) ∨
     (y S = 0 ∧ l = (coord (insert v S) - coord S - tag, 0)) ∨
     (y S = 1 ∧ l = (coord S - coord (insert v S), 0)))}

lemma source_tag {E F : Edges V} {v i j : V} (hF : DAG F) (hFs : Skel F = Skel E)
    (hU : Universal F v) (hS : Source F v) (hB : BadPair E v i j) :
    imset F (insert v (bad E v)) = 0 := by
  rw [source_upper hF hU hS ⟨bad_excl,⟨i,⟨j,hB⟩⟩⟩,←same_bad hFs,bad_zero]

lemma crossCuts_valid {E : Edges V} {v i j : V} (hU : Universal E v) (hB : BadPair E v i j)
    (x y : Set V → ℝ) : ∀ z ∈ lifts E v, ∀ l ∈ crossCuts E v x y, l.1 z ≤ l.2 := by
  rintro z ⟨F,hF,hFs,hL,rfl⟩ l ⟨S,hS,hEq⟩
  have hUF : Universal F v := by intro u hu; rw [hFs]; exact hU u hu
  obtain hs|ht := hL
  · have t := source_tag hF hFs hUF hs hB
    have b := source_upper hF hUF hs hS
    have hb : 0 ≤ imset F S ∧ imset F S ≤ 1 := by
      rcases binary F S with hz|hz <;> rw [hz] <;> norm_num
    rcases hEq with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals simp only [LinearMap.sub_apply,coord_apply,b,t]; linarith [hb.1,hb.2]
  · have t := sink_upper hF hUF ht (T := bad E v) bad_excl
    have b := sink_upper hF hUF ht hS.1
    have hb : 0 ≤ imset F S ∧ imset F S ≤ 1 := by
      rcases binary F S with hz|hz <;> rw [hz] <;> norm_num
    rcases hEq with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals simp only [LinearMap.sub_apply,coord_apply,b,t]; linarith [hb.1,hb.2]

lemma cross_face_generators {E X Y : Edges V} {v i j : V} (hU : Universal E v)
    (hB : BadPair E v i j) (hX : DAG X) (hXs : Skel X = Skel E) (hSX : Source X v)
    (hY : DAG Y) (hYs : Skel Y = Skel E) (hSY : Sink Y v) :
    lifts E v ∩ {z | CutOK (crossCuts E v (imset X) (imset Y)) z} =
      ({imset X,imset Y} : Set (Set V → ℝ)) := by
  have hUX : Universal X v := by intro u hu; rw [hXs]; exact hU u hu
  have hUY : Universal Y v := by intro u hu; rw [hYs]; exact hU u hu
  ext z
  constructor
  · rintro ⟨⟨F,hF,hFs,hL,rfl⟩,hCuts⟩
    have hUF : Universal F v := by intro u hu; rw [hFs]; exact hU u hu
    rcases hL with hf|hf
    · apply Or.inl
      have t := source_tag hF hFs hUF hf hB
      have ha (S : Set V) (hS : base v S) : imset F S = imset X S := by
        have b := source_upper hF hUF hf hS
        rcases binary X S with hz|hp
        · have he := hCuts _
            (show _ ∈ crossCuts E v (imset X) (imset Y) from
              ⟨S,hS,Or.inl ⟨hz,rfl⟩⟩)
          change imset F (insert v (bad E v)) - imset F (insert v S) = 0 at he
          linarith
        · have he := hCuts _
            (show _ ∈ crossCuts E v (imset X) (imset Y) from
              ⟨S,hS,Or.inr (Or.inl ⟨hp,rfl⟩)⟩)
          change imset F (insert v S) = 1 at he
          exact b.symm.trans (he.trans hp.symm)
      apply split_determine (v := v) ha
      intro S hS
      rw [source_upper hF hUF hf hS, source_upper hX hUX hSX hS,ha S hS]
    · apply Or.inr
      have t := sink_upper hF hUF hf (T := bad E v) bad_excl
      have ha (S : Set V) (hS : base v S) : imset F S = imset Y S := by
        have b := sink_upper hF hUF hf hS.1
        rcases binary Y S with hz|hp
        · have he := hCuts _
            (show _ ∈ crossCuts E v (imset X) (imset Y) from
              ⟨S,hS,Or.inr (Or.inr (Or.inl ⟨hz,rfl⟩))⟩)
          change imset F (insert v S) - imset F S - imset F (insert v (bad E v)) = 0 at he
          linarith
        · have he := hCuts _
            (show _ ∈ crossCuts E v (imset X) (imset Y) from
              ⟨S,hS,Or.inr (Or.inr (Or.inr ⟨hp,rfl⟩))⟩)
          change imset F S - imset F (insert v S) = 0 at he
          linarith
      apply split_determine (v := v) ha
      intro S hS
      rw [sink_upper hF hUF hf hS.1,sink_upper hY hUY hSY hS.1]
  · intro hz
    rcases hz with rfl|rfl
    · refine ⟨⟨X,hX,hXs,Or.inl hSX,rfl⟩,?_⟩
      rintro l ⟨S,hS,hEq⟩
      have t := source_tag hX hXs hUX hSX hB
      have b := source_upper hX hUX hSX hS
      rcases hEq with ⟨hz,rfl⟩|⟨hp,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      all_goals simp only [LinearMap.sub_apply,coord_apply,b,t]; linarith
    · refine ⟨⟨Y,hY,hYs,Or.inr hSY,rfl⟩,?_⟩
      rintro l ⟨S,hS,hEq⟩
      have t := sink_upper hY hUY hSY (T := bad E v) bad_excl
      have b := sink_upper hY hUY hSY hS.1
      rcases hEq with ⟨_,rfl⟩|⟨_,rfl⟩|⟨hz,rfl⟩|⟨hp,rfl⟩
      all_goals simp only [LinearMap.sub_apply,coord_apply,b,t] <;> linarith

/-- Every universal-source lift is adjacent to every universal-sink lift
when the base graph is not complete. -/
theorem cross_edge {E X Y : Edges V} {v i j : V} (hU : Universal E v) (hB : BadPair E v i j)
    (hX : DAG X) (hXs : Skel X = Skel E) (hSX : Source X v)
    (hY : DAG Y) (hYs : Skel Y = Skel E) (hSY : Sink Y v) :
    imset X ≠ imset Y ∧
      IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset X) (imset Y)) := by
  have hUX : Universal X v := by intro u hu; rw [hXs]; exact hU u hu
  have hUY : Universal Y v := by intro u hu; rw [hYs]; exact hU u hu
  refine ⟨?_,?_⟩
  · intro he
    have h0 := source_tag hX hXs hUX hSX hB
    have h1 := sink_upper hY hUY hSY (T := bad E v) bad_excl
    exact zero_ne_one (h0.symm.trans ((congrFun he _).trans h1))
  · apply (two_layers_face hU).trans
    rw [← convexHull_pair,← cross_face_generators hU hB hX hXs hSX hY hYs hSY]
    exact cut_face (crossCuts_valid hU hB _ _)


lemma complete_from_no_bad {E : Edges V} {v : V} (hU : Universal E v)
    (hB : ¬ ∃ i j, BadPair E v i j) : ∀ i j, i ≠ j → Skel E i j := by
  intro i j hne
  by_cases hi : i=v
  · subst i
    exact hU j hne.symm
  by_cases hj : j=v
  · subst j
    exact (hU i hne).symm
  by_contra hn
  exact hB ⟨i,j,hi,hj,hne,hn⟩

theorem diameter_three_dag {E F : Edges V} (hE : DAG E) (hF : DAG F)
    (hFs : Skel F = Skel E) (v : V) (hU : Universal E v) :
    WalkLE (cim (Skel E)) 3 (imset E) (imset F) := by
  classical
  let X := makeSource E v
  let Y := makeSink F v
  by_cases hBad : ∃ i j, BadPair E v i j
  · obtain ⟨i,j,hB⟩ := hBad
    have hUF : Universal F v := by intro u hu; rw [hFs]; exact hU u hu
    have hend : WalkLE (cim (Skel E)) 1 (imset Y) (imset F) := by
      by_cases heq : imset Y = imset F
      · rw [heq]
        exact .nil _ _
      · have hh := (universal_vertex_prescribed_edge hF v (fun q hq => (hUF q hq).symm)).resolve_left
          (fun he => heq he.symm)
        refine .cons heq ?_ (.nil 0 _)
        rw [segment_symm,←hFs]
        exact hh
    have hc := cross_edge hU hB (makeSource_dag hE v) (makeSource_skel hE v)
      (makeSource_source E v) (makeSink_dag hF v) ((makeSink_skel hF v).trans hFs)
      (makeSink_is_sink F v)
    have hmid : WalkLE (cim (Skel E)) 2 (imset X) (imset F) := .cons hc.1 hc.2 hend
    by_cases heq : imset X = imset E
    · rw [heq] at hmid
      exact hmid.weaken
    · refine .cons (fun he => heq he.symm) ?_ hmid
      rw [segment_symm]
      exact (own_source_step hE v hU).resolve_left heq
  · have hc := complete_from_no_bad hU hBad
    have h : imset E = imset F := by
      funext S
      by_cases hn : S.Nonempty
      · rw [imset_clique hE hn (fun i _ j _ => hc i j),
          imset_clique hF hn (fun i _ j _ he => by rw [hFs]; exact hc i j he)]
      · rw [Set.not_nonempty_iff_eq_empty.mp hn,empty_bit,empty_bit]
    rw [h]
    exact .nil _ _

/-- Constant diameter bound for arbitrary finite skeletons having a universal vertex. -/
theorem universal_polytope_walk_three {G : Edges V} {v : V} {x y : Set V → ℝ}
    (hU : ∀ i, i ≠ v → G v i) (hx : x ∈ (cim G).extremePoints ℝ)
    (hy : y ∈ (cim G).extremePoints ℝ) : WalkLE (cim G) 3 x y := by
  obtain ⟨E,hE,hEs,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨F,hF,hFs,rfl⟩ := extremePoints_convexHull_subset hy
  rw [←hEs]
  exact diameter_three_dag hE hF (hFs.trans hEs.symm) v (fun i hi => hEs.symm ▸ hU i hi)


lemma source_restrict (E : Edges V) (v : V) :
    restrict (makeSource E v) v = restrict E v := by
  funext i j
  exact propext ((makeSource_off E v i j i.property j.property).symm)

/-- The restriction map can send a genuine edge to any prescribed pair
of base imset vertices. -/
theorem edge_projects_to_base_pair {E : Edges V} (hE : DAG E) {v i j : V}
    (hU : Universal E v) (hB : BadPair E v i j)
    {x y : Set (Del v) → ℝ}
    (hx : x ∈ (cim (restrict (Skel E) v)).extremePoints ℝ)
    (hy : y ∈ (cim (restrict (Skel E) v)).extremePoints ℝ) :
    ∃ X Y : Edges V, DAG X ∧ DAG Y ∧ Skel X = Skel E ∧ Skel Y = Skel E ∧
      imset X ≠ imset Y ∧ IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset X) (imset Y)) ∧
      imset (restrict X v) = x ∧ imset (restrict Y v) = y := by
  obtain ⟨D,hD,hDs,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨F,hF,hFs,rfl⟩ := extremePoints_convexHull_subset hy
  let X := makeSource (liftEdges E v D) v
  let Y := liftEdges E v F
  have hXd : DAG X := makeSource_dag (lift_dag hD) v
  have hXs : Skel X = Skel E := (makeSource_skel (lift_dag hD) v).trans (lift_skel hE hDs)
  have hYd : DAG Y := lift_dag hF
  have hYs : Skel Y = Skel E := lift_skel hE hFs
  have hc := cross_edge hU hB hXd hXs (makeSource_source _ v) hYd hYs (lift_sink _ _ _)
  exact ⟨X,Y,hXd,hYd,hXs,hYs,hc.1,hc.2,
    by rw [show X = makeSource (liftEdges E v D) v from rfl,source_restrict,restrict_lift],
    by rw [show Y = liftEdges E v F from rfl,restrict_lift]⟩

lemma affine_edge_reflect {U W : Type*} {P : Set (U → ℝ)} {Q : Set (W → ℝ)}
    (f : (U → ℝ) →ᵃ[ℝ] (W → ℝ)) (hf : Function.Injective f) (hPQ : f '' P ⊆ Q)
    {x y : U → ℝ} (hP : Convex ℝ P) (hx : x ∈ P) (hy : y ∈ P)
    (hE : IsExtreme ℝ Q (segment ℝ (f x) (f y))) :
    IsExtreme ℝ P (segment ℝ x y) := by
  refine ⟨hP.segment_subset hx hy,?_⟩
  intro a ha b hb c hc hab
  have hs : f c ∈ segment ℝ (f x) (f y) := by rw [←image_segment ℝ f]; exact ⟨c,hc,rfl⟩
  have ho : f c ∈ openSegment ℝ (f a) (f b) := by rw [←image_openSegment ℝ f]; exact ⟨c,hab,rfl⟩
  have hh := hE.left_mem_of_mem_openSegment (hPQ ⟨a,ha,rfl⟩) (hPQ ⟨b,hb,rfl⟩) hs ho
  rw [←image_segment ℝ f] at hh
  obtain ⟨d,hd,he⟩ := hh
  exact (hf he) ▸ hd

/-- Nonadjacent base vertices stay nonadjacent as sink lifts, but the
opposite (source) layer gives a two-edge path in the ambient polytope. -/
theorem sink_lifts_exactly_two {E : Edges V} (hE : DAG E) {v i j : V}
    (hU : Universal E v) (hB : BadPair E v i j)
    {x y : Set (Del v) → ℝ}
    (hx : x ∈ (cim (restrict (Skel E) v)).extremePoints ℝ)
    (hy : y ∈ (cim (restrict (Skel E) v)).extremePoints ℝ) (hne : x ≠ y)
    (hNon : ¬ IsExtreme ℝ (cim (restrict (Skel E) v)) (segment ℝ x y)) :
    WalkLE (cim (Skel E)) 2 (liftImset E v x) (liftImset E v y) ∧
      liftImset E v x ≠ liftImset E v y ∧
      ¬ IsExtreme ℝ (cim (Skel E)) (segment ℝ (liftImset E v x) (liftImset E v y)) := by
  have hPX := hx.1
  have hPY := hy.1
  have hb : Convex ℝ (cim (restrict (Skel E) v)) := convex_convexHull ℝ _
  refine ⟨?_,fun he => hne (lift_injective E v he),fun he => hNon
    (affine_edge_reflect (liftImset E v) (lift_injective E v)
      (lift_cim_isExtreme hE v).subset hb hPX hPY he)⟩
  obtain ⟨D,hD,hDs,rfl⟩ := extremePoints_convexHull_subset hx
  obtain ⟨F,hF,hFs,rfl⟩ := extremePoints_convexHull_subset hy
  let M := makeSource E v
  rw [lift_imset_eq hE hDs,lift_imset_eq hE hFs]
  have hXd := cross_edge hU hB (makeSource_dag hE v) (makeSource_skel hE v)
    (makeSource_source E v) (lift_dag hD) (lift_skel hE hDs) (lift_sink E v D)
  have hYd := cross_edge hU hB (makeSource_dag hE v) (makeSource_skel hE v)
    (makeSource_source E v) (lift_dag hF) (lift_skel hE hFs) (lift_sink E v F)
  refine .cons (y := imset M) hXd.1.symm ?_ (.cons hYd.1 hYd.2 (.nil 0 _))
  rw [segment_symm]
  exact hXd.2

end SinkEdge.Cone
#print axioms ConeCuts.cut_face
#print axioms SinkEdge.Cone.own_source_step
#print axioms SinkEdge.Cone.two_layers_face
#print axioms SinkEdge.Cone.cross_edge
#print axioms SinkEdge.Cone.universal_polytope_walk_three
#print axioms SinkEdge.Cone.edge_projects_to_base_pair
#print axioms SinkEdge.Cone.sink_lifts_exactly_two

namespace SinkEdge.Nested
open Set Cone ConeCuts Sweep Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {V : Type*} [Fintype V] [DecidableEq V]

def Anchor (E : Edges V) (P : Set V) (i r : V) : Prop :=
  r ∈ P ∧ i ≠ r ∧ ¬ Skel E i r

structure AnchoredPair (E : Edges V) (v : V) (P Q : Set V) : Prop where
  sub : P ⊆ Q
  avoid : v ∉ Q
  strict : ∃ i ∈ Q, i ∉ P
  anchors : ∀ i, i ≠ v → ∃ r, Anchor E P i r

def Parents (F : Edges V) (v : V) (P : Set V) : Prop :=
  ∀ i, F i v ↔ i ∈ P

noncomputable def high (v : V) (S : Set V) : (Set V → ℝ) →ₗ[ℝ] ℝ := coord (insert v S)
noncomputable def lo (S : Set V) : (Set V → ℝ) →ₗ[ℝ] ℝ := coord S

lemma anchor_collider {E F : Edges V} {v i r : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hFs : Skel F = Skel E) (hi : i ≠ v) (ha : Anchor E P i r) :
    imset F (insert v ({i,r} : Set V)) = 1 ↔ F i v ∧ F r v := by
  have hr : r ≠ v := fun he => hN.avoid (he ▸ hN.sub ha.1)
  have hn : ¬ Skel F i r := by rw [hFs]; exact ha.2.2
  have he : insert v ({i,r} : Set V) = {i,v,r} := by
    ext j
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  rw [he]
  exact ⟨collider_forces hi hr ha.2.1 hn,fun he => collider_positive he.1 he.2⟩

lemma Q_no_witness {E F : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hFs : Skel F = Skel E) : imset F Q = 0 := by
  apply (binary F Q).resolve_right
  intro hp
  obtain ⟨i,hi⟩ := positive_witness hp
  obtain ⟨r,ha⟩ := hN.anchors i (fun he => hN.avoid (he ▸ hi.1))
  exact ha.2.2 (hFs ▸ Or.inr (hi.2 r (hN.sub ha.1) ha.2.1.symm))

lemma Q_tag {E F : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hFs : Skel F = Skel E) (hD : DAG F) (hU : Universal F v) :
    imset F (insert v Q) = 1 ↔ ∀ i ∈ Q, F i v := by
  exact (insert_nbr_positive_iff hD (universal_nbr hU hN.avoid)).trans
    (or_iff_right_of_imp (fun hp => (zero_ne_one ((Q_no_witness hN hFs).symm.trans hp)).elim))

noncomputable def outsideCuts (E : Edges V) (v : V) (P Q : Set V) :
    Set (Inequality (Set V)) :=
  {l | ∃ i r, i ≠ v ∧ Anchor E P i r ∧
      ((i ∈ P ∧ l = (high v ({i,r} : Set V),1)) ∨
       (i ∉ Q ∧ l = (- high v ({i,r} : Set V),0)))}

lemma outside_valid (E : Edges V) (v : V) (P Q : Set V) :
    ∀ x ∈ gens E, ∀ l ∈ outsideCuts E v P Q, l.1 x ≤ l.2 := by
  rintro x ⟨F,hF,hSk,rfl⟩ l ⟨i,r,_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩
  all_goals
    rcases binary F (insert v ({i,r} : Set V)) with he|he
    all_goals simp [high,he]

def OutsideGen (E : Edges V) (v : V) (P Q : Set V) : Set (Set V → ℝ) :=
  gens E ∩ {x | CutOK (outsideCuts E v P Q) x}

lemma outside_parent_bounds {E F : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hD : DAG F) (hFs : Skel F = Skel E) (hC : CutOK (outsideCuts E v P Q) (imset F)) :
    (∀ i ∈ P, F i v) ∧ (∀ i, F i v → i ∈ Q) := by
  have hp (i : V) (hi : i ∈ P) : F i v := by
    have hn : i ≠ v := fun he => hN.avoid (he ▸ hN.sub hi)
    obtain ⟨r,hr⟩ := hN.anchors i hn
    have h := hC _ ⟨i,r,hn,hr,Or.inl ⟨hi,rfl⟩⟩
    exact ((anchor_collider hN hFs hn hr).mp h).1
  refine ⟨hp,fun i hi => ?_⟩
  by_contra hQ
  have hn : i ≠ v := fun he => no_loop hD v (he ▸ hi)
  obtain ⟨r,hr⟩ := hN.anchors i hn
  have he := hC _ ⟨i,r,hn,hr,Or.inr ⟨hQ,rfl⟩⟩
  change - imset F (insert v ({i,r} : Set V)) = 0 at he
  have h1 := (anchor_collider hN hFs hn hr).mpr ⟨hi,hp r hr.1⟩
  linarith

noncomputable def betweenCuts (E : Edges V) (v : V) (P Q : Set V) :
    Set (Inequality (Set V)) :=
  {l | ∃ i r, i ∈ Q ∧ i ∉ P ∧ Anchor E P i r ∧
    l = (high v Q - high v ({i,r} : Set V),0)}

def NestedGen (E : Edges V) (v : V) (P Q : Set V) : Set (Set V → ℝ) :=
  OutsideGen E v P Q ∩ {x | CutOK (betweenCuts E v P Q) x}

lemma between_valid {E : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hU : Universal E v) : ∀ x ∈ OutsideGen E v P Q, ∀ l ∈ betweenCuts E v P Q, l.1 x ≤ l.2 := by
  rintro x ⟨⟨F,hF,hFs,rfl⟩,hO⟩ l ⟨i,r,hi,hnP,ha,rfl⟩
  have hUF : Universal F v := by intro i hi; rw [hFs]; exact hU i hi
  change imset F (insert v Q) - imset F (insert v ({i,r} : Set V)) ≤ 0
  rcases binary F (insert v Q) with h0|h1
  · rcases binary F (insert v ({i,r} : Set V)) with h|h <;> rw [h0,h] <;> norm_num
  · have hAll := (Q_tag hN hFs hF hUF).mp h1
    have hV : i ≠ v := fun he => hN.avoid (he ▸ hi)
    rw [h1,(anchor_collider hN hFs hV ha).mpr ⟨hAll i hi,hAll r (hN.sub ha.1)⟩,sub_self]

lemma nested_face {E : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hU : Universal E v) :
    IsExtreme ℝ (cim (Skel E)) (convexHull ℝ (NestedGen E v P Q)) :=
  (cut_face (outside_valid E v P Q)).trans (cut_face (between_valid hN hU))

lemma nested_cases {E F : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hU : Universal E v) (hD : DAG F) (hFs : Skel F = Skel E)
    (hO : CutOK (outsideCuts E v P Q) (imset F))
    (hC : CutOK (betweenCuts E v P Q) (imset F)) : Parents F v P ∨ Parents F v Q := by
  have hUF : Universal F v := by intro i hi; rw [hFs]; exact hU i hi
  obtain ⟨hP,hQ⟩ := outside_parent_bounds hN hD hFs hO
  rcases binary F (insert v Q) with hz|hp
  · left
    intro i
    refine ⟨fun hi => ?_,hP i⟩
    by_contra hn
    have hiQ := hQ i hi
    have hnv : i ≠ v := fun he => hN.avoid (he ▸ hiQ)
    obtain ⟨r,hr⟩ := hN.anchors i hnv
    have he := hC _ ⟨i,r,hiQ,hn,hr,rfl⟩
    change imset F (insert v Q) - imset F (insert v ({i,r} : Set V)) = 0 at he
    have hh := (anchor_collider hN hFs hnv hr).mpr ⟨hi,hP r hr.1⟩
    linarith
  · exact Or.inr (fun i => ⟨hQ i,(Q_tag hN hFs hD hUF).mp hp i⟩)

lemma tag_old {E F : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hD : DAG F) (hFs : Skel F = Skel E) (hU : Universal F v) (hP : Parents F v P) :
    imset F (insert v Q) = 0 := by
  obtain ⟨i,hi,hn⟩ := hN.strict
  exact (binary F _).resolve_right (fun hp => hn ((hP i).mp ((Q_tag hN hFs hD hU).mp hp i hi)))

lemma tag_new {E F : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hD : DAG F) (hFs : Skel F = Skel E) (hU : Universal F v) (hQ : Parents F v Q) :
    imset F (insert v Q) = 1 :=
  (Q_tag hN hFs hD hU).mpr (fun i hi => (hQ i).mpr hi)

lemma layer_is_nested {E F : Edges V} {v : V} {P Q : Set V} (hN : AnchoredPair E v P Q)
    (hD : DAG F) (hFs : Skel F = Skel E) (hU : Universal F v)
    (hL : Parents F v P ∨ Parents F v Q) : imset F ∈ NestedGen E v P Q := by
  have hParent (i : V) (hi : i ∈ P) : F i v :=
    hL.elim (fun h => (h i).mpr hi) (fun h => (h i).mpr (hN.sub hi))
  have hOut (i : V) (h : F i v) : i ∈ Q :=
    hL.elim (fun hp => hN.sub ((hp i).mp h)) (fun hq => (hq i).mp h)
  refine ⟨⟨⟨F,hD,hFs,rfl⟩,?_⟩,?_⟩
  · rintro l ⟨i,r,hn,ha,⟨hp,rfl⟩|⟨hq,rfl⟩⟩
    · exact (anchor_collider hN hFs hn ha).mpr ⟨hParent i hp,hParent r ha.1⟩
    · change - imset F (insert v ({i,r} : Set V)) = 0
      have h := (binary F (insert v ({i,r} : Set V))).resolve_right
        (fun he => hq (hOut i ((anchor_collider hN hFs hn ha).mp he).1))
      rw [h,neg_zero]
  · rintro l ⟨i,r,hi,hn,ha,rfl⟩
    change imset F (insert v Q) - imset F (insert v ({i,r} : Set V)) = 0
    have hiv : i ≠ v := fun he => hN.avoid (he ▸ hi)
    rcases hL with hp|hq
    · have h := (binary F (insert v ({i,r} : Set V))).resolve_right
        (fun he => hn ((hp i).mp ((anchor_collider hN hFs hiv ha).mp he).1))
      rw [h,tag_old hN hD hFs hU hp,sub_self]
    · rw [tag_new hN hD hFs hU hq,
        (anchor_collider hN hFs hiv ha).mpr ⟨(hq i).mpr hi,(hq r).mpr (hN.sub ha.1)⟩,sub_self]

lemma upper_value {F : Edges V} {v : V} {P S : Set V} (hD : DAG F) (hU : Universal F v)
    (hP : Parents F v P) (hn : v ∉ S) :
    imset F (insert v S) = if S ⊆ P then 1 else imset F S := by
  classical
  have hh := insert_nbr_positive_iff hD (universal_nbr hU hn)
  split_ifs with h
  · exact hh.mpr (Or.inr (fun i hi => (hP i).mpr (h hi)))
  · have he : imset F (insert v S) = 1 ↔ imset F S = 1 :=
      hh.trans (or_iff_left_of_imp (fun a => (h (fun i hi => (hP i).mp (a i hi))).elim))
    rcases binary F S with h0|h1
    · exact ((binary F _).resolve_right (fun hp => zero_ne_one (h0.symm.trans (he.mp hp)))).trans h0.symm
    · exact (he.mpr h1).trans h1.symm

lemma same_layer_base {F H : Edges V} {v : V} {P : Set V}
    (hF : DAG F) (hH : DAG H) (hUF : Universal F v) (hUH : Universal H v)
    (hFP : Parents F v P) (hHP : Parents H v P)
    (hE : ∀ S, base v S → imset F S = imset H S) : imset F = imset H := by
  classical
  apply split_determine (v := v) hE
  intro S hs
  rw [upper_value hF hUF hFP hs.1,upper_value hH hUH hHP hs.1,hE S hs]

def Changed (P Q S : Set V) : Prop := S ⊆ Q ∧ ¬ S ⊆ P
noncomputable def frozenCuts (v : V) (P Q : Set V) (x : Set V → ℝ) :
    Set (Inequality (Set V)) :=
  {l | ∃ S, base v S ∧ ¬ Changed P Q S ∧
    ((x S = 0 ∧ l = (-lo S,0)) ∨ (x S = 1 ∧ l = (lo S,1)))}

lemma frozen_valid {E : Edges V} {v : V} {P Q : Set V} (x : Set V → ℝ) :
    ∀ z ∈ NestedGen E v P Q, ∀ l ∈ frozenCuts v P Q x, l.1 z ≤ l.2 := by
  rintro z ⟨⟨⟨F,_,_,rfl⟩,_⟩,_⟩ l ⟨S,_,_,⟨_,rfl⟩|⟨_,rfl⟩⟩
  all_goals rcases binary F S with h|h <;> simp [lo,h]

lemma frozen_read {F X : Edges V} {v : V} {P Q : Set V}
    (h : CutOK (frozenCuts v P Q (imset X)) (imset F)) {S : Set V}
    (hb : base v S) (hs : ¬ Changed P Q S) : imset F S = imset X S := by
  rcases binary X S with hh|hh
  · have hx := h _ ⟨S,hb,hs,Or.inl ⟨hh,rfl⟩⟩
    change - imset F S = 0 at hx
    linarith
  · exact (h _ ⟨S,hb,hs,Or.inr ⟨hh,rfl⟩⟩).trans hh.symm

lemma frozen_self {F X : Edges V} {v : V} {P Q : Set V}
    (h : ∀ S, base v S → ¬ Changed P Q S → imset F S = imset X S) :
    CutOK (frozenCuts v P Q (imset X)) (imset F) := by
  rintro l ⟨S,hb,hs,⟨h0,rfl⟩|⟨h1,rfl⟩⟩
  · simp [lo,h S hb hs,h0]
  · simp [lo,h S hb hs,h1]

noncomputable def readOld (v : V) (Q S : Set V) : (Set V → ℝ) →ₗ[ℝ] ℝ :=
  high v S - high v Q
noncomputable def readNew (v : V) (Q S : Set V) : (Set V → ℝ) →ₗ[ℝ] ℝ :=
  lo S - high v S + high v Q

noncomputable def bitCuts (v : V) (P Q : Set V) (x : Set V → ℝ)
    (read : Set V → (Set V → ℝ) →ₗ[ℝ] ℝ) (cap : (Set V → ℝ) →ₗ[ℝ] ℝ) :
    Set (Inequality (Set V)) :=
  {l | ∃ S, base v S ∧ Changed P Q S ∧
    ((x S = 0 ∧ l = (-read S,0)) ∨ (x S = 1 ∧ l = (read S-cap,0)))}

lemma bitcuts_valid {F : Edges V} {v : V} {P Q : Set V} (x : Set V → ℝ)
    {f : Set V → (Set V → ℝ) →ₗ[ℝ] ℝ} {t : (Set V → ℝ) →ₗ[ℝ] ℝ}
    (hf : ∀ S, base v S → Changed P Q S → 0 ≤ f S (imset F) ∧ f S (imset F) ≤ t (imset F)) :
    ∀ l ∈ bitCuts v P Q x f t, l.1 (imset F) ≤ l.2 := by
  rintro l ⟨S,hb,hC,⟨_,rfl⟩|⟨_,rfl⟩⟩
  · exact neg_nonpos.mpr (hf S hb hC).1
  · exact sub_nonpos.mpr (hf S hb hC).2

lemma bitcuts_read {F X : Edges V} {v : V} {P Q : Set V}
    {f : Set V → (Set V → ℝ) →ₗ[ℝ] ℝ} {t : (Set V → ℝ) →ₗ[ℝ] ℝ}
    (hc : CutOK (bitCuts v P Q (imset X) f t) (imset F)) (ht : t (imset F) = 1)
    {S : Set V} (hb : base v S) (hC : Changed P Q S) :
    f S (imset F) = imset X S := by
  rcases binary X S with h|h
  · have h1 := hc _ ⟨S,hb,hC,Or.inl ⟨h,rfl⟩⟩
    change -f S (imset F) = 0 at h1
    linarith
  · have h1 := hc _ ⟨S,hb,hC,Or.inr ⟨h,rfl⟩⟩
    change f S (imset F) - t (imset F) = 0 at h1
    linarith

lemma bitcuts_equal {F : Edges V} {v : V} {P Q : Set V} (x : Set V → ℝ)
    {f : Set V → (Set V → ℝ) →ₗ[ℝ] ℝ} {t : (Set V → ℝ) →ₗ[ℝ] ℝ}
    (hf : ∀ S, base v S → Changed P Q S → f S (imset F) = t (imset F) * x S) :
    CutOK (bitCuts v P Q x f t) (imset F) := by
  rintro l ⟨S,hb,hC,⟨h,rfl⟩|⟨h,rfl⟩⟩ <;> simp [hf S hb hC,h]

/-- The two affine read functions pick out the old and new base bits,
respectively, on the two nested layers. -/
lemma old_reads {E F : Edges V} {v : V} {P Q S : Set V} (hN : AnchoredPair E v P Q)
    (hF : DAG F) (hFs : Skel F = Skel E) (hU : Universal F v) (hP : Parents F v P)
    (hb : base v S) (hC : Changed P Q S) :
    readOld v Q S (imset F) = imset F S ∧ readNew v Q S (imset F) = 0 := by
  have hh : imset F (insert v S) = imset F S := by
    rw [upper_value hF hU hP hb.1,if_neg hC.2]
  simp [readOld,readNew,lo,high,hh,tag_old hN hF hFs hU hP]

lemma new_reads {E F : Edges V} {v : V} {P Q S : Set V} (hN : AnchoredPair E v P Q)
    (hF : DAG F) (hFs : Skel F = Skel E) (hU : Universal F v) (hQ : Parents F v Q)
    (hb : base v S) (hC : Changed P Q S) :
    readOld v Q S (imset F) = 0 ∧ readNew v Q S (imset F) = imset F S := by
  have hh : imset F (insert v S) = 1 := by
    rw [upper_value hF hU hQ hb.1,if_pos hC.1]
  simp [readOld,readNew,lo,high,hh,tag_new hN hF hFs hU hQ]

noncomputable def oldCap (v : V) (Q : Set V) : (Set V → ℝ) →ₗ[ℝ] ℝ :=
  high v ({v} : Set V) - high v Q

lemma oldCap_value (F : Edges V) (v : V) (Q : Set V) :
    oldCap v Q (imset F) = 1 - imset F (insert v Q) := by
  have hs : insert v ({v} : Set V) = insert v ∅ := by ext i; simp
  change imset F (insert v ({v} : Set V)) - imset F (insert v Q) = _
  rw [hs,insert_empty_bit]

/-- Two nested exact parent-set layers are joined by a genuine edge
whenever lower coordinates agree outside the newly contained subsets. -/
theorem nested_parent_edge {E X Y : Edges V} {v : V} {P Q : Set V}
    (hN : AnchoredPair E v P Q) (hU : Universal E v)
    (hX : DAG X) (hXs : Skel X = Skel E) (hx : Parents X v P)
    (hY : DAG Y) (hYs : Skel Y = Skel E) (hy : Parents Y v Q)
    (hoff : ∀ S, base v S → ¬ Changed P Q S → imset X S = imset Y S) :
    imset X ≠ imset Y ∧ IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset X) (imset Y)) := by
  have hUX : Universal X v := by intro i hi; rw [hXs]; exact hU _ hi
  have hUY : Universal Y v := by intro i hi; rw [hYs]; exact hU _ hi
  have hXtag := tag_old hN hX hXs hUX hx
  have hYtag := tag_new hN hY hYs hUY hy
  refine ⟨?_,?_⟩
  · intro he
    exact zero_ne_one (hXtag.symm.trans ((congrFun he _).trans hYtag))
  · let T := NestedGen E v P Q ∩ {z | CutOK (frozenCuts v P Q (imset X)) z}
    let L := bitCuts v P Q (imset X) (readOld v Q) (oldCap v Q) ∪
      bitCuts v P Q (imset Y) (readNew v Q) (high v Q)
    have hT : IsExtreme ℝ (cim (Skel E)) (convexHull ℝ T) :=
      (nested_face hN hU).trans (cut_face (frozen_valid (imset X)))
    have valid : ∀ z ∈ T, ∀ l ∈ L, l.1 z ≤ l.2 := by
      rintro z ⟨⟨⟨⟨F,hF,hFs,rfl⟩,hO⟩,hC⟩,hFrozen⟩ l hl
      have hUF : Universal F v := by intro i hi; rw [hFs]; exact hU _ hi
      have bitBounds (S : Set V) : 0 ≤ imset F S ∧ imset F S ≤ 1 := by
        rcases binary F S with h|h <;> rw [h] <;> norm_num
      rcases nested_cases hN hU hF hFs hO hC with hp|hq
      · have ht := tag_old hN hF hFs hUF hp
        rcases hl with hl|hl
        · apply bitcuts_valid _ ?_ l hl
          intro S hS hC
          have hh := old_reads hN hF hFs hUF hp hS hC
          simpa [hh.1,oldCap_value,ht] using bitBounds S
        · apply bitcuts_valid _ ?_ l hl
          intro S hS hC
          have hh := old_reads hN hF hFs hUF hp hS hC
          simp [hh.2,high,ht]
      · have ht := tag_new hN hF hFs hUF hq
        rcases hl with hl|hl
        · apply bitcuts_valid _ ?_ l hl
          intro S hS hC
          have hh := new_reads hN hF hFs hUF hq hS hC
          simp [hh.1,oldCap_value,ht]
        · apply bitcuts_valid _ ?_ l hl
          intro S hS hC
          have hh := new_reads hN hF hFs hUF hq hS hC
          simpa [hh.2,high,ht] using bitBounds S
    have endpoints : T ∩ {z | CutOK L z} = ({imset X,imset Y} : Set (Set V → ℝ)) := by
      ext z
      constructor
      · rintro ⟨⟨⟨⟨⟨F,hF,hFs,rfl⟩,hO⟩,hC⟩,hFrozen⟩,hL⟩
        have hUF : Universal F v := by intro i hi; rw [hFs]; exact hU _ hi
        rcases nested_cases hN hU hF hFs hO hC with hp|hq
        · apply Or.inl
          apply same_layer_base hF hX hUF hUX hp hx
          intro S hb
          by_cases hC : Changed P Q S
          · have ht : oldCap v Q (imset F) = 1 := by rw [oldCap_value,tag_old hN hF hFs hUF hp,sub_zero]
            rw [←(old_reads hN hF hFs hUF hp hb hC).1]
            exact bitcuts_read (fun l hl => hL l (Or.inl hl)) ht hb hC
          · exact frozen_read hFrozen hb hC
        · apply Or.inr
          apply same_layer_base hF hY hUF hUY hq hy
          intro S hb
          by_cases hC : Changed P Q S
          · have ht : high v Q (imset F) = 1 := tag_new hN hF hFs hUF hq
            rw [←(new_reads hN hF hFs hUF hq hb hC).2]
            exact bitcuts_read (fun l hl => hL l (Or.inr hl)) ht hb hC
          · exact (frozen_read hFrozen hb hC).trans (hoff S hb hC)
      · rintro (rfl|rfl)
        · refine ⟨⟨layer_is_nested hN hX hXs hUX (Or.inl hx),frozen_self (fun _ _ _ => rfl)⟩,?_⟩
          rintro l (hl|hl)
          · exact bitcuts_equal (imset X) (fun S hb hC => by
              simp [oldCap_value,hXtag,(old_reads hN hX hXs hUX hx hb hC).1]) l hl
          · exact bitcuts_equal (imset Y) (fun S hb hC => by
              simp [high,hXtag,(old_reads hN hX hXs hUX hx hb hC).2]) l hl
        · refine ⟨⟨layer_is_nested hN hY hYs hUY (Or.inr hy),frozen_self (fun S hb hc => (hoff S hb hc).symm)⟩,?_⟩
          rintro l (hl|hl)
          · exact bitcuts_equal (imset X) (fun S hb hC => by
              simp [oldCap_value,hYtag,(new_reads hN hY hYs hUY hy hb hC).1]) l hl
          · exact bitcuts_equal (imset Y) (fun S hb hC => by
              simp [high,hYtag,(new_reads hN hY hYs hUY hy hb hC).2]) l hl
    apply hT.trans
    rw [←convexHull_pair,←endpoints]
    exact cut_face valid

/-- A pair with one common anchored parent set and common base bits contained
in that set is connected in at most two edges, via an own-base sink lift. -/
theorem same_anchored_parent_walk_two {E X Y : Edges V} {v : V} {P : Set V}
    (hN : AnchoredPair E v P {i | i ≠ v}) (hU : Universal E v)
    (hX : DAG X) (hXs : Skel X = Skel E) (hx : Parents X v P)
    (hY : DAG Y) (hYs : Skel Y = Skel E) (hy : Parents Y v P)
    (hoff : ∀ S, base v S → S ⊆ P → imset X S = imset Y S) :
    WalkLE (cim (Skel E)) 2 (imset X) (imset Y) := by
  let Z := makeSink Y v
  have hUY : Universal Y v := by intro i hi; rw [hYs]; exact hU _ hi
  have hZ : DAG Z := makeSink_dag hY v
  have hZs := (makeSink_skel hY v).trans hYs
  have hQ : Parents Z v {i | i ≠ v} := by
    intro i
    constructor
    · intro he heq
      change i = v at heq
      subst i
      exact no_loop hZ v he
    · intro hi
      change i ≠ v at hi
      simp [Z,makeSink,hi,show Skel Y i v from (hUY i hi).symm]
  have h1 := nested_parent_edge hN hU hX hXs hx hZ hZs hQ (fun S hb hC => by
    apply (hoff S hb ?_).trans (makeSink_off Y hb.1).symm
    by_contra hn
    exact hC ⟨fun i hi he => hb.1 (he ▸ hi),hn⟩)
  have h2 := nested_parent_edge hN hU hY hYs hy hZ hZs hQ (fun S hb _ => (makeSink_off Y hb.1).symm)
  exact .cons h1.1 h1.2 (.cons h2.1.symm (by rw [segment_symm]; exact h2.2) (.nil 0 _))


def ExactGen (E : Edges V) (v : V) (P : Set V) : Set (Set V → ℝ) :=
  {x | ∃ F : Edges V, DAG F ∧ Skel F = Skel E ∧ Parents F v P ∧ x = imset F}

theorem nested_layers_exact {E : Edges V} {v : V} {P Q : Set V}
    (hN : AnchoredPair E v P Q) (hU : Universal E v) :
    NestedGen E v P Q = ExactGen E v P ∪ ExactGen E v Q := by
  ext x
  constructor
  · rintro ⟨⟨⟨F,hF,hFs,rfl⟩,hO⟩,hB⟩
    rcases nested_cases hN hU hF hFs hO hB with hp|hq
    · exact Or.inl ⟨F,hF,hFs,hp,rfl⟩
    · exact Or.inr ⟨F,hF,hFs,hq,rfl⟩
  · rintro (⟨F,hF,hFs,hp,rfl⟩|⟨F,hF,hFs,hq,rfl⟩)
    · exact layer_is_nested hN hF hFs (fun i hi => hFs.symm ▸ hU i hi) (Or.inl hp)
    · exact layer_is_nested hN hF hFs (fun i hi => hFs.symm ▸ hU i hi) (Or.inr hq)

theorem anchored_exact_face {E : Edges V} {v : V} {P Q : Set V}
    (hN : AnchoredPair E v P Q) :
    IsExtreme ℝ (cim (Skel E)) (convexHull ℝ (ExactGen E v P)) := by
  have heq : OutsideGen E v P P = ExactGen E v P := by
    ext x
    constructor
    · rintro ⟨⟨F,hF,hFs,rfl⟩,hO⟩
      have hin (i : V) (hi : i ∈ P) : F i v := by
        have hn : i ≠ v := fun he => hN.avoid (he ▸ hN.sub hi)
        obtain ⟨r,ha⟩ := hN.anchors i hn
        have h1 := hO _ ⟨i,r,hn,ha,Or.inl ⟨hi,rfl⟩⟩
        exact ((anchor_collider hN hFs hn ha).mp h1).1
      refine ⟨F,hF,hFs,fun i => ⟨fun hi => ?_,hin i⟩,rfl⟩
      by_contra hP
      have hn : i ≠ v := fun he => no_loop hF v (he ▸ hi)
      obtain ⟨r,ha⟩ := hN.anchors i hn
      have hz := hO _ ⟨i,r,hn,ha,Or.inr ⟨hP,rfl⟩⟩
      change - imset F (insert v ({i,r} : Set V)) = 0 at hz
      have h1 := (anchor_collider hN hFs hn ha).mpr ⟨hi,hin r ha.1⟩
      linarith
    · rintro ⟨F,hF,hFs,hp,rfl⟩
      refine ⟨⟨F,hF,hFs,rfl⟩,?_⟩
      rintro l ⟨i,r,hn,ha,⟨hi,rfl⟩|⟨hi,rfl⟩⟩
      · exact (anchor_collider hN hFs hn ha).mpr ⟨(hp _).mpr hi,(hp _).mpr ha.1⟩
      · change - imset F (insert v ({i,r} : Set V)) = 0
        have hz := (binary F (insert v ({i,r} : Set V))).resolve_right
          (fun he => hi ((hp _).mp ((anchor_collider hN hFs hn ha).mp he).1))
        rw [hz,neg_zero]
  rw [←heq]
  exact cut_face (outside_valid E v P P)

/-- Any nonedge intrinsic to the fixed-parent face under the two-step
hypotheses has exact ambient distance two. -/
theorem same_anchored_parent_exact_two {E X Y : Edges V} {v : V} {P : Set V}
    (hN : AnchoredPair E v P {i | i ≠ v}) (hU : Universal E v)
    (hX : DAG X) (hXs : Skel X = Skel E) (hx : Parents X v P)
    (hY : DAG Y) (hYs : Skel Y = Skel E) (hy : Parents Y v P)
    (hoff : ∀ S, base v S → S ⊆ P → imset X S = imset Y S)
    (hne : imset X ≠ imset Y)
    (hNon : ¬ IsExtreme ℝ (convexHull ℝ (ExactGen E v P)) (segment ℝ (imset X) (imset Y))) :
    WalkLE (cim (Skel E)) 2 (imset X) (imset Y) ∧ imset X ≠ imset Y ∧
      ¬ IsExtreme ℝ (cim (Skel E)) (segment ℝ (imset X) (imset Y)) := by
  refine ⟨same_anchored_parent_walk_two hN hU hX hXs hx hY hYs hy hoff,hne,?_⟩
  intro h
  have hs := (anchored_exact_face hN).subset
  have hfirst : imset X ∈ convexHull ℝ (ExactGen E v P) := subset_convexHull _ _
    ⟨X,hX,hXs,hx,rfl⟩
  have hsecond : imset Y ∈ convexHull ℝ (ExactGen E v P) := subset_convexHull _ _
    ⟨Y,hY,hYs,hy,rfl⟩
  apply hNon
  refine ⟨(convex_convexHull ℝ _).segment_subset hfirst hsecond,?_⟩
  intro a ha b hb z hz hOpen
  exact h.left_mem_of_mem_openSegment (hs ha) (hs hb) hz hOpen

end SinkEdge.Nested
#print axioms SinkEdge.Nested.nested_layers_exact
#print axioms SinkEdge.Nested.anchored_exact_face
#print axioms SinkEdge.Nested.nested_parent_edge
#print axioms SinkEdge.Nested.same_anchored_parent_walk_two
#print axioms SinkEdge.Nested.same_anchored_parent_exact_two

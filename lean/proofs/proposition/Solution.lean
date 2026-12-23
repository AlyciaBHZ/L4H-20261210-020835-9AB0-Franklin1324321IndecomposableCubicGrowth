import Target

namespace Franklin1324321
variable {n : ℕ} {p : Equiv.Perm (Fin n)}
abbrev Good (n : ℕ) := {π : Equiv.Perm (Fin n) //
    SumIndecomposable π ∧ Avoids132 π ∧ Avoids4321 π}

def Drops (p : Equiv.Perm (Fin n)) (s : Set (Fin n)) :=
  ∃ i ∈ s, ∃ j ∈ s, i < j ∧ p j < p i

lemma leftward (h : Avoids132 p) {i j k : Fin n} (hi : i ≤ j) (hj : j < k)
    (hp : p k < p j) : p k < p i := by
  rcases hi.eq_or_lt with rfl|ht
  · exact hp
  by_contra! he
  exact h ⟨i,j,k,ht,hj,he.lt_of_ne (p.injective.ne (ht.trans hj).ne),hp⟩

/-- On a 321-free side, the inversions form a single rectangle. -/
lemma rect (h : Avoids132 p) (s : Set (Fin n)) (x : Fin n)
    (no : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k → p j < p i → p k < p j → False) :
    ∃ a b : Fin n, ∀ i ∈ s, ∀ j ∈ s, i < j →
      (p j < p i ↔ i ≤ a ∧ a < j ∧ j ≤ b) := by
  classical
  by_cases hd : Drops p s
  swap
  · exact ⟨x,x,fun i hi j hj hij => ⟨fun he => False.elim (hd ⟨i,hi,j,hj,hij,he⟩),
      fun he => False.elim (he.2.1.not_ge he.2.2)⟩⟩
  obtain ⟨u,hu,v,hv,huv,hvu⟩ := hd
  let A := Finset.univ.filter (fun i => i ∈ s ∧ ∃ j ∈ s, i < j ∧ p j < p i)
  let B := Finset.univ.filter (fun j => j ∈ s ∧ ∃ i ∈ s, i < j ∧ p j < p i)
  have na : A.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,v,hv,huv,hvu⟩⟩
  have nb : B.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,u,hu,huv,hvu⟩⟩
  let a := A.max' na
  let b := B.max' nb
  obtain ⟨ha,y,hy,hay,hya⟩ := (Finset.mem_filter.mp (A.max'_mem na)).2
  obtain ⟨hb,z,hz,hzb,hbz⟩ := (Finset.mem_filter.mp (B.max'_mem nb)).2
  have endAfter (i : Fin n) (hi : i ∈ s) (j : Fin n) (hj : j ∈ s)
      (hij : i < j) (he : p j < p i) : a < j := by
    by_contra! hn
    exact no i hi j hj y hy hij (hn.trans_lt hay) he (leftward h hn hay hya)
  have startLe (i : Fin n) (hi : i ∈ s) (j : Fin n) (hj : j ∈ s)
      (hij : i < j) (he : p j < p i) : i ≤ a :=
    Finset.le_max' A i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,j,hj,hij,he⟩)
  refine ⟨a,b,?_⟩
  intro i hi j hj hij
  constructor
  · intro he
    exact ⟨startLe i hi j hj hij he,endAfter i hi j hj hij he,
      Finset.le_max' B j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,i,hi,hij,he⟩)⟩
  · rintro ⟨hia,haj,hjb⟩
    have hab := endAfter z hz b hb hzb hbz
    have hba : p b < p a := by
      rcases le_or_gt a z with haz|hza
      · exact leftward h haz hzb hbz
      by_contra! hn
      have hh := hn.lt_of_ne (p.injective.ne hab.ne)
      exact no z hz a ha y hy hza hay (hh.trans hbz) hya
    apply leftward h hia haj
    rcases hjb.eq_or_lt with rfl|hjb
    · exact hba
    by_contra! hn
    exact haj.not_ge (startLe j hj b hb hjb (hba.trans_le hn))

end Franklin1324321

namespace Franklin1324321
variable {n : ℕ}

abbrev Code (n : ℕ) := Fin n × Bool × Fin n × Fin n

def descr (c : Code n) (i j : Fin n) :=
  let m := c.1
  let a := c.2.2.1
  let b := c.2.2.2
  (i ≤ m ∧ m < j) ∨
    (((c.2.1 = true ∧ j ≤ m) ∨ (c.2.1 = false ∧ m < i)) ∧ i ≤ a ∧ a < j ∧ j ≤ b)

/-- The position of the maximum, the active side and the rectangle suffice. -/
lemma coding (hn : 2 ≤ n) (q : Good n) :
    ∃ c : Code n, ∀ i j, i < j → (q.val j < q.val i ↔ descr c i j) := by
  let p := q.val
  obtain ⟨hi,h,g⟩ := q.property
  let t : Fin n := ⟨n-1,by omega⟩
  let m := p.symm t
  have top (i : Fin n) (hne : i ≠ m) : p i < p m := by
    have he : p m = t := p.apply_symm_apply t
    have := p.injective.ne hne
    change (p i).val < (p m).val
    have ht : (p m).val = n-1 := congrArg Fin.val he
    omega
  have hm : m < t := by
    by_contra! hh
    have ht : t.val = n-1 := rfl
    apply hi
    refine ⟨n-1,by omega,by omega,?_⟩
    intro i hlt
    have hu := top i (by omega)
    change (p i).val < n-1
    omega
  have cross (i j : Fin n) (hil : i ≤ m) (hjr : m < j) : p j < p i :=
    leftward h hil hjr (top _ hjr.ne')
  change ∃ c : Code n, ∀ i j, i < j → (p j < p i ↔ descr c i j)
  by_cases hl : Drops p (Set.Iic m)
  · obtain ⟨x,hx,y,hy,hxy,hyx⟩ := hl
    change y ≤ m at hy
    have hr (i j : Fin n) (hmi : m < i) (hij : i < j) : ¬p j < p i :=
      fun he => g ⟨x,y,i,j,hxy,hy.trans_lt hmi,hij,he,cross y i hy hmi,hyx⟩
    obtain ⟨a,b,H⟩ := rect h (Set.Iic m) m (by
      intro i _ j _ k hk hij hjk hji hkj
      exact g ⟨i,j,k,t,hij,hjk,lt_of_le_of_lt hk hm,cross k t hk hm,hkj,hji⟩)
    refine ⟨(m,true,a,b),?_⟩
    intro i j hij
    simp only [descr]
    by_cases hj : j ≤ m
    · have hi' := hij.le.trans hj
      rw [H i hi' j hj hij]
      simp [hj,hj.not_gt]
    by_cases hx' : i ≤ m
    · simp [hx',lt_of_not_ge hj,cross i j hx' (lt_of_not_ge hj)]
    · simp [hx',hj,hr i j (lt_of_not_ge hx') hij]
  · have hh (i j : Fin n) (hj : j ≤ m) (hij : i < j) : ¬p j < p i :=
      fun he => hl ⟨i,hij.le.trans hj,j,hj,hij,he⟩
    obtain ⟨a,b,H⟩ := rect h (Set.Ioi m) m (by
      intro i hi' j _ k _ hij hjk hji hkj
      exact g ⟨m,i,j,k,hi',hij,hjk,hkj,hji,cross m i le_rfl hi'⟩)
    refine ⟨(m,false,a,b),?_⟩
    intro i j hij
    simp only [descr]
    by_cases hi' : m < i
    · rw [H i hi' j (hi'.trans hij) hij]
      simp [hi',hi'.not_ge]
    by_cases hj : j ≤ m
    · simp [hi',hj.not_gt,hh i j hj hij]
    · have hl' := le_of_not_gt hi'
      simp [hl',lt_of_not_ge hj,cross i j hl' (lt_of_not_ge hj)]

lemma invExt {p q : Equiv.Perm (Fin n)}
    (h : ∀ i j, i < j → (p j < p i ↔ q j < q i)) : p = q := by
  have aux (i j : Fin n) (hp : p i < p j) : q i < q j := by
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact lt_of_le_of_ne (le_of_not_gt (mt (h i j hij).mpr hp.not_gt)) (q.injective.ne hij.ne)
    · exact False.elim (hp.ne rfl)
    · exact (h j i hij).mp hp
  have hm : StrictMono (fun x => q (p.symm x)) := by
    intro x y hxy
    exact aux _ _ (by simpa)
  apply Equiv.ext
  intro i
  have hh := congrFun hm.eq_id (p i)
  simpa using hh.symm

lemma upper (hn : 2 ≤ n) : count n ≤ n * (2 * (n * n)) := by
  classical
  choose c hc using coding hn
  have hin : Function.Injective c := by
    intro p q he
    apply Subtype.ext
    apply invExt
    intro i j hij
    rw [hc p i j hij,hc q i j hij,he]
  have hb := Nat.card_le_card_of_injective c hin
  change Nat.card (Good n) ≤ _
  simpa [Code,Nat.card_prod] using hb

end Franklin1324321

namespace Franklin1324321
variable {n : ℕ}

structure Cuts (n : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hab : a < b
  hbc : b < c
  hc : c < n

namespace Cuts
variable (s : Cuts n)

/-- Exchange two initial increasing blocks, then put the lowest values at the end. -/
def value (i : ℕ) :=
  if i < s.a then n - s.c + (s.b - s.a) + i
  else if i < s.b then n - s.c + (i - s.a)
  else if i < s.c then n - s.c + i
  else i - s.c

lemma lt (i : Fin n) : s.value i < n := by
  have := s.hab
  have := s.hbc
  have := s.hc
  unfold value
  split_ifs <;> omega

lemma ne (i j : Fin n) (hij : i < j) : s.value i ≠ s.value j := by
  have := s.hab
  have := s.hbc
  have := s.hc
  unfold value
  split_ifs <;> omega

noncomputable def perm : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => (⟨s.value i,s.lt i⟩ : Fin n))
    (Finite.injective_iff_bijective.mp (by
      intro i j he
      have hv : s.value i = s.value j := congrArg Fin.val he
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (s.ne i j h hv)
      · exact h
      · exact False.elim (s.ne j i h hv.symm)))

lemma inv (i j : Fin n) (hij : i < j) : s.perm j < s.perm i ↔
    (i.val < s.c ∧ s.c ≤ j.val) ∨
    (i.val < s.a ∧ s.a ≤ j.val ∧ j.val < s.b) := by
  have := s.hab
  have := s.hbc
  have := s.hc
  change s.value j < s.value i ↔ _
  unfold value
  split_ifs <;> omega

lemma valid : SumIndecomposable s.perm ∧ Avoids132 s.perm ∧ Avoids4321 s.perm := by
  have := s.ha
  have := s.hab
  have := s.hbc
  have := s.hc
  refine ⟨?_,?_,?_⟩
  · rintro ⟨k,hk,hkn,h⟩
    by_cases he : s.c ≤ k
    · have hh : s.value (s.c-1) < k := h ⟨s.c-1,by omega⟩ (by simp;omega)
      unfold value at hh
      split_ifs at hh <;> omega
    · have hh : s.value (min (k-1) (s.a-1)) < k :=
        h ⟨min (k-1) (s.a-1),by omega⟩ (by simp;omega)
      by_cases hbk : k ≤ s.b
      · unfold value at hh
        split_ifs at hh <;> omega
      · have h' : s.value (k-1) < k := h ⟨k-1,by omega⟩ (by simp;omega)
        unfold value at h'
        split_ifs at h' <;> omega
  · rintro ⟨i,j,k,hij,hjk,hik,hkj⟩
    have h := (s.inv j k hjk).mp hkj
    exact hik.not_gt ((s.inv i k (hij.trans hjk)).mpr (by omega))
  · rintro ⟨i,j,k,l,hij,hjk,hkl,hlk,hkj,hji⟩
    rw [s.inv k l hkl] at hlk
    rw [s.inv j k hjk] at hkj
    rw [s.inv i j hij] at hji
    omega

end Cuts

end Franklin1324321

namespace Franklin1324321
variable {n : ℕ}

/-- Recover c from the final value, a from the minimum of the prefix, then b. -/
lemma distinctCuts (s t : Cuts n) (h : s.perm = t.perm) :
    s.a = t.a ∧ s.b = t.b ∧ s.c = t.c := by
  have E (i : ℕ) (hi : i < n) : s.value i = t.value i :=
    congrArg Fin.val (congrArg (fun p : Equiv.Perm (Fin n) => p ⟨i,hi⟩) h)
  have := s.ha
  have := s.hab
  have := s.hbc
  have := s.hc
  have := t.ha
  have := t.hab
  have := t.hbc
  have := t.hc
  have ec : s.c = t.c := by
    have hh := E (n-1) (by omega)
    unfold Cuts.value at hh
    split_ifs at hh <;> omega
  have ea : s.a = t.a := by
    have hh := E s.a (by omega)
    unfold Cuts.value at hh
    split_ifs at hh <;> omega
  refine ⟨ea,?_,ec⟩
  have hh := E 0 (by omega)
  unfold Cuts.value at hh
  split_ifs at hh; omega

abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m

def splitAt (n : ℕ) (x : Triple (n/4)) : Cuts n :=
  ⟨x.1.val+1,n/4+x.2.1.val+1,2*(n/4)+x.2.2.val+1,
    by omega, by omega, by omega, by omega⟩

lemma lower (n : ℕ) : (n/4)^3 ≤ count n := by
  let c (x : Triple (n/4)) := splitAt n x
  let f : Triple (n/4) → Good n := fun x => ⟨(c x).perm,(c x).valid⟩
  have hf : Function.Injective f := by
    intro x y h
    have he := distinctCuts (c x) (c y) (congrArg Subtype.val h)
    simp only [c,splitAt] at he
    ext <;> omega
  have H := Nat.card_le_card_of_injective f hf
  change _ ≤ Nat.card (Good n)
  simpa [Triple,Nat.card_prod,pow_succ,mul_assoc] using H

end Franklin1324321

open Franklin1324321

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨1/512,2,8,by norm_num,by norm_num,by decide,?_⟩
  intro n hn
  have hn' : n ≤ 8 * (n/4) := by omega
  have hh : (n : ℝ) ≤ 8 * (↑(n/4 : ℕ) : ℝ) := by exact_mod_cast hn'
  have hl : (↑(n/4 : ℕ) : ℝ)^3 ≤ count n := by exact_mod_cast lower n
  have hu : (count n : ℝ) ≤ (n : ℝ) * (2 * (n * (n : ℝ))) := by
    exact_mod_cast upper (n := n) (by omega)
  constructor
  · have hp := pow_le_pow_left₀ (by positivity) hh 3
    linarith
  · linarith
